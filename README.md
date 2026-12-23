# Game of Life is Turing Complete: a complete formalization in Lean

This project contains a formalization in Lean 4 that Conway's Game of Life is Turing complete. The  
final result can be read in `GameOfLifeFormalization/FiniteTheorem.lean`, as the theorem  
`FiniteTheorem.life_finite_turing_complete`.

A `#print axioms` check gives only three axioms: `propext`, `Classical.choice` and `Quot.sound`. It passes the [comparator](https://github.com/leanprover/comparator) (see `verify/`).

## How it works

An important thing to note is that it does not use `native_decide`, even though one has to run the  
Game of Life for many generations. This is achieved by using a minimal set of structures, a  
fork gate and an eater, and then geometrical composition arguments to prove Boolean completeness.

The basic signal in this setup is an LWSS (lightweight spaceship). These ships have the nice  
property that if they collide at the right angle they destroy each other. This makes creating an inhibit gate  
(`a ∧ ¬b`) easy. Then one can take advantage of the fact that a fork gate produces two ship signals,  
where one of them is a rotated ship. Then the eater can then remove the east facing one, creating a turn gate.

Lastly, constant signals can take advantage of these setups to create the rest of the gates, and  
their composition gives us Boolean completeness.

However, the fork gate still needs to be run, and running it without `native_decide` can take all  
of the available resources. This is why a bitvec layer is implemented. The bitvec layer is the Game  
of Life's rule lifted into bitwise operations on bit strings (`BitVec`), with one bit per cell of a  
bounding box (`step_bitboard`, see `BitvecLayer.lean`), and then mapped back to the finset, so that  
while the box's outer ring stays empty, iterating the bitvec step equals iterating the Life step on  
finsets (`decode_iterate`). Such bitvec theorems allow us to run these gates many generations into  
the future inside Lean's trusted kernel, as big-number arithmetic checked by `decide +kernel`.

This is why, under the folder `GameOfLifeFormalization/Hardware/bits/`, we see the gates written as  
bitvec strings (`forkBody.txt`, `eater.txt`). One can run, for example, `#eval bitvecToFinset forkBody_box forkBody_bits`  inside the  
Lean project to get the finset representation.

One more ingredient needed for Turing completeness is register machinery. This is where the other  
text file, `registerShapes.txt`, enters. it contains the still  
lifes (block, loaf, beehive, boat, pond, ship) whose arrangement encodes a register's value, and  
which glider salvos from the factories rewrite to increment, decrement and test it.

## Architecture diagram

```text
                        ┌────────────────────────── BitVec layer ───────────────────────────┐
                        │   boards as numbers, kernel-checked certificates                       │
                        │   [BitvecLayer.lean] [BitsFile.lean] [BitCert.lean]                    │
                        └────┬───────────────────────┬────────────────────────────┬────────┘
                              ▼                         ▼                              ▼
    Game of Life ──────▶ Geometry & ───────────▶ Gates: fork + eater          Registers: still lifes,
    basics               Symmetry                (derived: turn, inh,         reactions, factories
    [Basic.lean]         [Symm.lean]              wire + constant signal      [Register.lean]
    [LifeInfinite.lean]  [Mirror.lean]            = Boolean completeness)     [RegisterTable.lean]
                         [BoxConfinement.lean]   [Circuit.lean]               [Factory.lean]
                                                 [Primitives.lean]            [ZoneCore.lean]
                                                 [Basis.lean]                     │
                                                 [StdBlock.lean]                  │
                                                 [Logic/BooleanCircuit.lean]      │
                                                     │                            │
                                                     ▼                            ▼
                                                 Layout: lanes, zones, global loop
                                                 [Lane.lean] [Polyline.lean]
                                                 [ZoneModule.lean] [GlobalLoop.lean]
                                                                   │
                                                                   ▼
    Mathlib Turing machines ◀──── counter machines ◀─────────── Life pattern
                                  [Logic/CounterMachine.lean]  [FiniteProof.lean]
(final theorem: life_finite_turing_complete, in [FiniteTheorem.lean])
```

## Other remarks

The proof is around 10k lines excluding the comments and any empty lines. The work tries to follow a non-constructive philosophy where components are shown to exist rather than written out. A general theorem proves that a part with the needed properties exists, and the proof then picks one with Classical.choose, instead of building it cell by cell or finding it with an outside search. The advantage of this choice is that the proof depends on what a part does and not on how it is built. This has three consequences. First, the proofs are general. Second, the kernel never has to evaluate the large structures (only the small basic tiles are simulated). Third, there is no generated data to trust or to try to synchronize. Therefore, changing a parameter and replacing a tile means only the facts about the changed part need rechecking, as long as it keeps the hypothesized properties. 

&nbsp;

Completing this project relied heavily on Opus 5.5.

## References

The construction relies heavily on the paper "GOL in GOL in HOL: Verified Circuits in Conway's Game of Life" by Myreen and Carneiro (2025) (https://arxiv.org/abs/2504.00263). In particular, using LWSS as a basic signal and the fork gate is taken as is from that paper. The formalization adds the bit-board certificates that let Lean run them inside the kernel and the geometric composition that result to Turing completeness.

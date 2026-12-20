import GameOfLifeFormalization

/-- **The Game of Life is Turing complete**: the formalization's result, restated under the
    challenge's name. -/
theorem GameOfLife.turing_complete : FiniteStatement.FiniteTuringComplete :=
  FiniteTheorem.life_finite_turing_complete

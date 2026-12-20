module

public import PLaplaceComparison.Scale

@[expose] public section


namespace PLaplace.Existence

noncomputable def normalized (f : ℝ → ℝ) (b x : ℝ) := f (b*x) / f b

end PLaplace.Existence

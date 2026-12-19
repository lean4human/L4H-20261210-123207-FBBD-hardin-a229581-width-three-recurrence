-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.StatisticalMechanics.Potts.StripDefects.HardinA229581Strip

open D5.S3.StatisticalMechanics.Potts.StripDefects

/- The helper definitions in Target and the upstream normalization predicate are private,
   so the bridge works on the unfolded goal without naming them. Each recursion step is
   exposed by `show` on a list of the form `r :: rs`. -/

private theorem hardin229581_count_eq (n : ℕ) :
    hardin229581Count n = HardinA229581Strip.a n := by
  unfold hardin229581Count HardinA229581Strip.a
  congr 2
  funext A
  generalize List.ofFn (fun i j => A (i, j)) = L
  congr 2
  cases L with
  | nil => rfl
  | cons r rs =>
    show _ + _ = _ + _
    congr 1
    induction rs generalizing r with
    | nil => rfl
    | cons t ts ih =>
      show _ + _ + _ = _ + _ + _
      rw [ih]
      rfl

theorem wishpool_solution : wishpool_target_prop := by
  intro m
  simpa only [hardin229581_count_eq] using HardinA229581Strip.result m

-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.StatisticalMechanics.Potts.StripDefects.HardinA229581Strip

private theorem hardin229581_count_eq (n : ℕ) :
    hardin229581Count n = D5.S3.StatisticalMechanics.Potts.StripDefects.HardinA229581Strip.a n := rfl

theorem wishpool_solution : wishpool_target_prop := by
  intro m
  simpa only [hardin229581_count_eq] using
    D5.S3.StatisticalMechanics.Potts.StripDefects.HardinA229581Strip.result m

import Target
import EqualFidelity

theorem wishpool_solution : wishpool_target_prop := by
  intro channel hrepr n _
  exact SixC1B.suprema_eq_of_optimal_commuting channel
    (SixC1B.optimal_for_every_channel channel hrepr) n

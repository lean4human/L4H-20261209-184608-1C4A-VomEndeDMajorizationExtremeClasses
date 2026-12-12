-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S3.Quantum.QuantumChannels.DMajorizationExtremeClassInfinitude

set_option maxRecDepth 4096 in
theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  apply D5.S3.Quantum.QuantumChannels.DMajorizationExtremeClassInfinitude.result
  intro n d hd A
  by_cases hn : 0 < n
  · exact h n hn d hd A
  · have hzero : n = 0 := by omega
    subst n
    refine ⟨{A}, ?_⟩
    intro X _
    refine ⟨A, Finset.mem_singleton_self A, 1, ?_, ?_, ?_⟩
    · exact (Matrix.unitaryGroup (Fin 0) ℂ).one_mem
    · simp
    · exact Matrix.ext fun i _ => Fin.elim0 i

import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155720 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9799982325021837320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨⟨[⟨.and, [0, 1]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [5, 2]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 6]⟩,
    ⟨.or, [7, 10]⟩], 11⟩, ?_, Nat.le_refl 6, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel

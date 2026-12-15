import Target

theorem efw17_pair {n : ℕ} (S A : Finset (Fin n)) (i : Fin n) (hi : i ∈ S) (hA : i ∉ A) :
    (-1 : ℤ) ^ (S ∩ insert i A).card = -(-1 : ℤ) ^ (S ∩ A).card := by
  rw [Finset.inter_insert_of_mem hi, Finset.card_insert_of_notMem
    (fun h => hA (Finset.mem_inter.mp h).2), pow_succ]
  ring

theorem efw17_split {n : ℕ} (F : Family n) (S : Finset (Fin n)) (i : Fin n) (hi : i ∈ S)
    (hF : downset F) :
    unnormalizedWalsh F S =
      ∑ A ∈ F.filter (fun A => i ∉ A ∧ insert i A ∉ F), (-1 : ℤ) ^ (S ∩ A).card := by
  classical
  unfold unnormalizedWalsh
  set P := F.filter (fun A => i ∉ A ∧ insert i A ∈ F)
  set Q := F.filter (fun A => i ∉ A ∧ insert i A ∉ F)
  set R := F.filter (fun A => i ∈ A)
  have hR : R = P.image (insert i) := by
    ext B
    simp only [R, P, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hB, hiB⟩
      refine ⟨B.erase i, ⟨hF B hB _ (Finset.erase_subset i B), Finset.notMem_erase i B, ?_⟩, ?_⟩
      · rw [Finset.insert_erase hiB]; exact hB
      · exact Finset.insert_erase hiB
    · rintro ⟨A, ⟨_, _, hiA⟩, rfl⟩
      exact ⟨hiA, Finset.mem_insert_self i A⟩
  have hinj : Set.InjOn (insert i) (P : Set (Finset (Fin n))) := by
    intro A hA B hB h
    simp only [P, Finset.coe_filter, Set.mem_ofPred_eq] at hA hB
    have h' : insert i A = insert i B := h
    rw [← Finset.erase_insert hA.2.1, h', Finset.erase_insert hB.2.1]
  have hsplit : F = R ∪ (P ∪ Q) := by
    ext A
    simp only [R, P, Q, Finset.mem_union, Finset.mem_filter]
    by_cases h1 : i ∈ A <;> by_cases h2 : insert i A ∈ F <;> simp [h1, h2]
  have hd1 : Disjoint R (P ∪ Q) := by
    rw [Finset.disjoint_left]
    intro A hA hA'
    simp only [R, P, Q, Finset.mem_union, Finset.mem_filter] at hA hA'
    rcases hA' with h | h <;> exact h.2.1 hA.2
  have hd2 : Disjoint P Q := by
    rw [Finset.disjoint_left]
    intro A hA hA'
    simp only [P, Q, Finset.mem_filter] at hA hA'
    exact hA'.2.2 hA.2.2
  have hRsum : ∑ A ∈ R, (-1 : ℤ) ^ (S ∩ A).card = -∑ A ∈ P, (-1 : ℤ) ^ (S ∩ A).card := by
    rw [hR, Finset.sum_image hinj, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro A hA
    simp only [P, Finset.mem_filter] at hA
    exact efw17_pair S A i hi hA.2.1
  rw [hsplit, Finset.sum_union hd1, Finset.sum_union hd2, hRsum]
  ring

theorem wishpool_solution : wishpool_target_prop := by
  intro n F hF S i hi
  have hS := efw17_split F S i hi hF
  have hI := efw17_split F {i} i (Finset.mem_singleton_self i) hF
  have hone : ∀ A ∈ F.filter (fun A => i ∉ A ∧ insert i A ∉ F),
      (-1 : ℤ) ^ (({i} : Finset (Fin n)) ∩ A).card = 1 := by
    intro A hA
    simp only [Finset.mem_filter] at hA
    rw [Finset.singleton_inter_of_notMem hA.2.1, Finset.card_empty, pow_zero]
  rw [hS, hI, Finset.sum_congr rfl hone]
  calc |∑ A ∈ F.filter (fun A => i ∉ A ∧ insert i A ∉ F), (-1 : ℤ) ^ (S ∩ A).card|
      ≤ ∑ A ∈ F.filter (fun A => i ∉ A ∧ insert i A ∉ F), |(-1 : ℤ) ^ (S ∩ A).card| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ A ∈ F.filter (fun A => i ∉ A ∧ insert i A ∉ F), (1 : ℤ) := by
        apply Finset.sum_congr rfl
        intro A _
        rw [abs_pow, abs_neg, abs_one, one_pow]

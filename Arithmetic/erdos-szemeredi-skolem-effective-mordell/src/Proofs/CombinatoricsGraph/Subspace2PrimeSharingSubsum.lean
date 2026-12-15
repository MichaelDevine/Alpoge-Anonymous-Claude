module
public import Proofs.WittSubspace.Subspace2AbsStruct102

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.Subspace2

variable {ι : Type*}

private def primeSharingSubsumGraph (p : ι → ℕ) (𝓑 : Finset (Finset ι)) : SimpleGraph ι :=
  SimpleGraph.fromRel fun i j => p i = p j ∧ ∃ I ∈ 𝓑, i ∈ I ∧ j ∈ I

private def IsCombinatoricsGraphExistsPred18 (p : ι → ℕ) (𝓑 : Finset (Finset ι)) (i : ι) : Prop :=
  ∃ j, (primeSharingSubsumGraph p 𝓑).Reachable i j ∧ ∃ I ∈ 𝓑, j ∈ I ∧ ∃ k ∈ I, p k ≠ p j

private def IsCombinatoricsGraphNePred2 (p : ι → ℕ) (𝓑 : Finset (Finset ι)) (i : ι) : Prop :=
  p i ≠ 1 ∧ ¬IsCombinatoricsGraphExistsPred18 p 𝓑 i

private def absDef_470 (p e : ι → ℕ) (𝓑 : Finset (Finset ι)) (i : ι) : ℕ :=
  sInf (e '' {j | (primeSharingSubsumGraph p 𝓑).Reachable i j})

open Classical in
private def IsCombinatoricsGraphExistsPred42 (p e : ι → ℕ) (𝓑 : Finset (Finset ι)) (m₀ P : ℕ) (i : ι) : ℕ :=
  if IsCombinatoricsGraphNePred2 p 𝓑 i then P * ((absDef_470 p e 𝓑 i - m₀) / P) else 0

variable {p e : ι → ℕ} {𝓑 : Finset (Finset ι)}

private theorem combinatorics_graph_exists_lem_44 {i j : ι} (h : (primeSharingSubsumGraph p 𝓑).Adj i j) :
    p i = p j ∧ i ≠ j ∧ ∃ I ∈ 𝓑, i ∈ I ∧ j ∈ I := by
  rcases (SimpleGraph.fromRel_adj _ _ _).1 h with
    ⟨coeff_ne_zero_of_val_lem, ⟨hp, I, hI, hi, hj⟩ | ⟨hp, I, hI, hj, hi⟩⟩
  · exact ⟨hp, coeff_ne_zero_of_val_lem, I, hI, hi, hj⟩
  · exact ⟨hp.symm, coeff_ne_zero_of_val_lem, I, hI, hi, hj⟩

private theorem combinatorics_graph_eq_lem_4988 {i j : ι} (h : (primeSharingSubsumGraph p 𝓑).Reachable i j) :
    p i = p j := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => rfl
  | cons hadj _ ih => exact (combinatorics_graph_exists_lem_44 hadj).1.trans ih

private theorem combinatorics_graph_prop_lem_974 {I : Finset ι} (hI : I ∈ 𝓑) {i j : ι} (hi : i ∈ I) (hj : j ∈ I)
    (hp : p i = p j) : (primeSharingSubsumGraph p 𝓑).Reachable i j := by
  by_cases hij : i = j
  · exact hij ▸ SimpleGraph.Reachable.refl _
  · exact SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ _ _).2
      ⟨hij, Or.inl ⟨hp, I, hI, hi, hj⟩⟩)

private theorem combinatorics_graph_ne_lem_58 {B : ℕ}
    (hB : ∀ I ∈ 𝓑, ∀ i ∈ I, ∀ j ∈ I, i ≠ j → p i ≠ 1 →
      (p i ≠ p j → e i < B) ∧ (p i = p j → e i < e j + B))
    {u v : ι} (w : (primeSharingSubsumGraph p 𝓑).Walk u v) : p u ≠ 1 → e u ≤ e v + w.length * B := by
  induction w with
  | nil => intro _; simp
  | cons hadj w ih =>
    intro hp
    obtain ⟨hpe, coeff_ne_zero_of_val_lem, I, hI, ha, hb⟩ := combinatorics_graph_exists_lem_44 hadj
    have h1 := (hB I hI _ ha _ hb coeff_ne_zero_of_val_lem hp).2 hpe
    have h2 := ih fun h => hp (hpe.trans h)
    rw [SimpleGraph.Walk.length_cons, add_mul, one_mul]
    omega

private theorem card_le_lem_686 [Fintype ι] {B : ℕ}
    (hB : ∀ I ∈ 𝓑, ∀ i ∈ I, ∀ j ∈ I, i ≠ j → p i ≠ 1 →
      (p i ≠ p j → e i < B) ∧ (p i = p j → e i < e j + B))
    {u v : ι} (h : (primeSharingSubsumGraph p 𝓑).Reachable u v) (hp : p u ≠ 1) :
    e u ≤ e v + (Fintype.card ι - 1) * B := by
  obtain ⟨w, hw⟩ := h.exists_isPath
  have hlen := hw.length_lt
  calc e u ≤ e v + w.length * B := combinatorics_graph_ne_lem_58 hB w hp
    _ ≤ e v + (Fintype.card ι - 1) * B := by
      gcongr
      omega

private theorem card_lt_lem_58 [Fintype ι] {B : ℕ}
    (hB : ∀ I ∈ 𝓑, ∀ i ∈ I, ∀ j ∈ I, i ≠ j → p i ≠ 1 →
      (p i ≠ p j → e i < B) ∧ (p i = p j → e i < e j + B))
    {i : ι} (hp : p i ≠ 1) (ha : IsCombinatoricsGraphExistsPred18 p 𝓑 i) : e i < Fintype.card ι * B := by
  obtain ⟨j, hij, I, hI, hj, k, hk, hpk⟩ := ha
  have hpj : p j ≠ 1 := (combinatorics_graph_eq_lem_4988 hij) ▸ hp
  have hjk : j ≠ k := fun h => hpk (h ▸ rfl)
  have h1 := (hB I hI j hj k hk hjk hpj).1 (Ne.symm hpk)
  have h2 := card_le_lem_686 hB hij hp
  have hc : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨i⟩
  have h3 := Nat.succ_mul (Fintype.card ι - 1) B
  rw [Nat.succ_eq_add_one, Nat.sub_add_cancel hc] at h3
  omega

private theorem combinatorics_graph_iff_lem_504 {i j : ι} (h : (primeSharingSubsumGraph p 𝓑).Reachable i j) :
    absDef_470 p e 𝓑 i = absDef_470 p e 𝓑 j ∧ (IsCombinatoricsGraphExistsPred18 p 𝓑 i ↔ IsCombinatoricsGraphExistsPred18 p 𝓑 j) := by
  refine ⟨?_, ⟨fun ⟨x, hx, hr⟩ => ⟨x, h.symm.trans hx, hr⟩,
    fun ⟨x, hx, hr⟩ => ⟨x, h.trans hx, hr⟩⟩⟩
  have hs : {x | (primeSharingSubsumGraph p 𝓑).Reachable i x} = {x | (primeSharingSubsumGraph p 𝓑).Reachable j x} :=
    Set.ext fun x => ⟨fun hx => h.symm.trans hx, fun hx => h.trans hx⟩
  simp only [absDef_470, hs]

private theorem combinatorics_graph_eq_lem_1036 {m₀ P : ℕ} {i j : ι} (h : (primeSharingSubsumGraph p 𝓑).Reachable i j) :
    IsCombinatoricsGraphExistsPred42 p e 𝓑 m₀ P i = IsCombinatoricsGraphExistsPred42 p e 𝓑 m₀ P j := by
  obtain ⟨artin_galois_exists_of_submodule_matrix_lem, h_step_hyp_47502⟩ := combinatorics_graph_iff_lem_504 (e := e) h
  have hl : IsCombinatoricsGraphNePred2 p 𝓑 i ↔ IsCombinatoricsGraphNePred2 p 𝓑 j := by
    rw [IsCombinatoricsGraphNePred2, IsCombinatoricsGraphNePred2, combinatorics_graph_eq_lem_4988 h, h_step_hyp_47502]
  by_cases hi : IsCombinatoricsGraphNePred2 p 𝓑 i
  · simp only [IsCombinatoricsGraphExistsPred42, hi, hl.1 hi, ↓reduceIte, artin_galois_exists_of_submodule_matrix_lem]
  · simp only [IsCombinatoricsGraphExistsPred42, hi, mt hl.2 hi, ↓reduceIte]

private theorem combinatorics_graph_exists_lem_454 (i : ι) :
    (∃ j, (primeSharingSubsumGraph p 𝓑).Reachable i j ∧ e j = absDef_470 p e 𝓑 i) ∧
      ∀ j, (primeSharingSubsumGraph p 𝓑).Reachable i j → absDef_470 p e 𝓑 i ≤ e j := by
  refine ⟨?_, fun j hj => Nat.sInf_le ⟨j, hj, rfl⟩⟩
  obtain ⟨j, hj, h_le_hyp_13486⟩ := Nat.sInf_mem (s := e '' {j | (primeSharingSubsumGraph p 𝓑).Reachable i j})
    ⟨e i, i, SimpleGraph.Reachable.refl _, rfl⟩
  exact ⟨j, hj, h_le_hyp_13486⟩

private theorem combinatorics_graph_eq_zero_lem_32 {m₀ P : ℕ} (hP : 0 < P) (i : ι) :
    P ∣ IsCombinatoricsGraphExistsPred42 p e 𝓑 m₀ P i ∧ IsCombinatoricsGraphExistsPred42 p e 𝓑 m₀ P i ≤ absDef_470 p e 𝓑 i - m₀ ∧
      (IsCombinatoricsGraphNePred2 p 𝓑 i → absDef_470 p e 𝓑 i - m₀ < IsCombinatoricsGraphExistsPred42 p e 𝓑 m₀ P i + P) ∧
      (¬IsCombinatoricsGraphNePred2 p 𝓑 i → IsCombinatoricsGraphExistsPred42 p e 𝓑 m₀ P i = 0) := by
  by_cases hi : IsCombinatoricsGraphNePred2 p 𝓑 i
  · have core_arithmetic_eq_lem_15176 : IsCombinatoricsGraphExistsPred42 p e 𝓑 m₀ P i = P * ((absDef_470 p e 𝓑 i - m₀) / P) := by
      simp only [IsCombinatoricsGraphExistsPred42, hi, ↓reduceIte]
    rw [core_arithmetic_eq_lem_15176]
    have h1 := Nat.div_add_mod (absDef_470 p e 𝓑 i - m₀) P
    have h2 := Nat.mod_lt (absDef_470 p e 𝓑 i - m₀) hP
    exact ⟨Dvd.intro _ rfl, Nat.mul_div_le _ _, fun _ => by omega, fun h => absurd hi h⟩
  · have core_arithmetic_eq_lem_15176 : IsCombinatoricsGraphExistsPred42 p e 𝓑 m₀ P i = 0 := by simp only [IsCombinatoricsGraphExistsPred42, hi, ↓reduceIte]
    rw [core_arithmetic_eq_lem_15176]
    exact ⟨dvd_zero _, Nat.zero_le _, fun h => absurd h hi, fun _ => rfl⟩

private theorem combinatorics_graph_eq_lem_4148 {I : Finset ι} (hI : I ∈ 𝓑) {i j : ι} (hi : i ∈ I) (hj : j ∈ I)
    (hl : IsCombinatoricsGraphNePred2 p 𝓑 i) : p j = p i ∧ (primeSharingSubsumGraph p 𝓑).Reachable i j := by
  have hpj : p j = p i := by
    by_contra h
    exact hl.2 ⟨i, SimpleGraph.Reachable.refl _, I, hI, hi, j, hj, h⟩
  exact ⟨hpj, combinatorics_graph_prop_lem_974 hI hi hj hpj.symm⟩

public theorem compress_sunit_exponents_mod_period : CardStruct64 := by
  intro ι _ _ p e 𝓑 B m₀ P hP hB
  have hle : ∀ i, IsCombinatoricsGraphExistsPred42 p e 𝓑 m₀ P i ≤ e i := fun i =>
    (combinatorics_graph_eq_zero_lem_32 (e := e) (m₀ := m₀) hP i).2.1.trans
      ((Nat.sub_le _ _).trans ((combinatorics_graph_exists_lem_454 i).2 i (SimpleGraph.Reachable.refl _)))
  refine ⟨fun i => e i - IsCombinatoricsGraphExistsPred42 p e 𝓑 m₀ P i, fun i => ⟨Nat.sub_le _ _, ?_, fun hlt => ?_⟩,
    fun i hp => ?_, fun I hI => ?_⟩ <;> dsimp only at *
  · rw [Nat.sub_sub_self (hle i)]
    exact (combinatorics_graph_eq_zero_lem_32 hP i).1
  · obtain ⟨-, h2, -, h4⟩ := combinatorics_graph_eq_zero_lem_32 (e := e) (m₀ := m₀) hP i
    have hl : IsCombinatoricsGraphNePred2 p 𝓑 i := by
      by_contra h
      have := h4 h
      omega
    have artin_galois_exists_of_submodule_matrix_lem := (combinatorics_graph_exists_lem_454 (p := p) (e := e) (𝓑 := 𝓑) i).2 i (SimpleGraph.Reachable.refl _)
    exact ⟨by omega, hl.1⟩
  · by_cases ha : IsCombinatoricsGraphExistsPred18 p 𝓑 i
    · have h1 := card_lt_lem_58 hB hp ha
      have h2 := (combinatorics_graph_eq_zero_lem_32 (e := e) (m₀ := m₀) hP i).2.2.2 fun h => h.2 ha
      omega
    · have hl : IsCombinatoricsGraphNePred2 p 𝓑 i := ⟨hp, ha⟩
      obtain ⟨-, -, h3, -⟩ := combinatorics_graph_eq_zero_lem_32 (e := e) (m₀ := m₀) hP i
      have h3 := h3 hl
      obtain ⟨j, hj, h_le_hyp_13486⟩ := (combinatorics_graph_exists_lem_454 (e := e) i).1
      have h4 := card_le_lem_686 hB hj hp
      have h5 : (Fintype.card ι - 1) * B ≤ Fintype.card ι * B :=
        Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      omega
  · by_cases polynomial_rings_le_of_mvpoly_poly_lem_152 : ∃ i ∈ I, IsCombinatoricsGraphNePred2 p 𝓑 i
    · obtain ⟨i₀, hi₀, hl₀⟩ := polynomial_rings_le_of_mvpoly_poly_lem_152
      refine ⟨IsCombinatoricsGraphExistsPred42 p e 𝓑 m₀ P i₀, fun i hi => ⟨?_, fun _ j hj => ?_⟩⟩
      · rw [combinatorics_graph_eq_lem_1036 (combinatorics_graph_eq_lem_4148 hI hi₀ hi hl₀).2]
        have := hle i
        omega
      · rw [(combinatorics_graph_eq_lem_4148 hI hi₀ hj hl₀).1, (combinatorics_graph_eq_lem_4148 hI hi₀ hi hl₀).1]
    · refine ⟨0, fun i hi => ⟨?_, fun h => absurd h (lt_irrefl 0)⟩⟩
      rw [(combinatorics_graph_eq_zero_lem_32 (e := e) (m₀ := m₀) hP i).2.2.2 fun hl => polynomial_rings_le_of_mvpoly_poly_lem_152 ⟨i, hi, hl⟩]
      simp

end Arithmetic2.Roth.Subspace2

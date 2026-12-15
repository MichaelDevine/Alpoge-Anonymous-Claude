module
public import Proofs.CoreArithmetic.DualGroupMatrixEq798

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.Dual
namespace CoreArithmeticNs2420
open CoreArithmeticGroupNs

variable {g : ℕ}

def mvpoly_poly_exists_lem_126 (M : ℕ) (n : Fin g ⊕ Fin g → ℤ) : Fin g ⊕ Fin g → ℚ := fun j => (n j : ℚ) / M

def IsSubmoduleIffPred (M : ℕ) (n : Fin g ⊕ Fin g → ℤ) : CoreArithmeticNs172 g M := fun j => (n j : ZMod (M ^ 2))

theorem core_arithmetic_eq_lem_11356 (l q q' : Fin g ⊕ Fin g → ℚ) : derivDef_2 l (q + q') = derivDef_2 l q + derivDef_2 l q' := by
  unfold derivDef_2
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply]; ring

theorem core_arithmetic_eq_lem_22492 (l q : Fin g ⊕ Fin g → ℚ) : derivDef_2 l (-q) = -derivDef_2 l q := by
  unfold derivDef_2
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.neg_apply]; ring

def coreArithmeticDef_1532 (M : ℕ) (P : AddSubgroup (Fin g ⊕ Fin g → ℚ)) : AddSubgroup (CoreArithmeticNs172 g M) where
  carrier := {a | ∃ n, IsSubmoduleIffPred M n = a ∧ mvpoly_poly_exists_lem_126 M n ∈ P}
  zero_mem' := ⟨0, by funext j; simp [IsSubmoduleIffPred], by convert P.zero_mem using 1; funext j; simp [mvpoly_poly_exists_lem_126]⟩
  add_mem' := by
    rintro _ _ ⟨n, rfl, hn⟩ ⟨n', rfl, hn'⟩
    exact ⟨n + n', by funext j; simp [IsSubmoduleIffPred], by convert P.add_mem hn hn' using 1; funext j; simp [mvpoly_poly_exists_lem_126, add_div]⟩
  neg_mem' := by
    rintro _ ⟨n, rfl, hn⟩
    exact ⟨-n, by funext j; simp [IsSubmoduleIffPred], by convert P.neg_mem hn using 1; funext j; simp [mvpoly_poly_exists_lem_126, neg_div]⟩

theorem core_arithmetic_eq_lem_22428 {M : ℕ} (hM : 0 < M) {n n' : Fin g ⊕ Fin g → ℤ} (h : IsSubmoduleIffPred M n = IsSubmoduleIffPred M n') :
    ∃ k : Fin g ⊕ Fin g → ℤ, mvpoly_poly_exists_lem_126 M n = mvpoly_poly_exists_lem_126 M n' + fun j => (M : ℚ) * k j := by
  have hk : ∀ j, ∃ k : ℤ, n j = n' j + (M : ℤ) ^ 2 * k := fun j => by
    obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (n' j) (n j) (M ^ 2)).1 (congrFun h j).symm
    exact ⟨k, by push_cast at hk; linarith⟩
  choose k hk using hk
  have prop_fld_1538 : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  refine ⟨k, funext fun j => ?_⟩
  simp only [mvpoly_poly_exists_lem_126, Pi.add_apply]
  rw [hk j]
  push_cast
  field_simp

theorem core_arithmetic_iff_lem_748 {M : ℕ} (hM : 0 < M) {P : AddSubgroup (Fin g ⊕ Fin g → ℚ)}
    (hP : ∀ k : Fin g ⊕ Fin g → ℤ, (fun j => (M : ℚ) * k j) ∈ P) {n : Fin g ⊕ Fin g → ℤ} :
    IsSubmoduleIffPred M n ∈ coreArithmeticDef_1532 M P ↔ mvpoly_poly_exists_lem_126 M n ∈ P := by
  refine ⟨?_, fun h => ⟨n, rfl, h⟩⟩
  rintro ⟨n', h, hn'⟩
  obtain ⟨k, hk⟩ := core_arithmetic_eq_lem_22428 hM h.symm
  rw [hk]
  exact P.add_mem hn' (hP k)

theorem core_arithmetic_prop_of_matrix_lem_110 {M : ℕ} (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ) {P : AddSubgroup (Fin g ⊕ Fin g → ℚ)}
    (hP : ∀ k : Fin g ⊕ Fin g → ℤ, (fun j => (M : ℚ) * k j) ∈ P) (hden : ∀ q ∈ P, ∃ n, q = mvpoly_poly_exists_lem_126 M n)
    (Q : (Fin g → ℂ) → Prop) (hQ : ∀ z, Q z ↔ ∃ q ∈ P, z = convex_measure_exists_lem_240 τ q) : PolynomialRingsRepresentsNs τ M Q (coreArithmeticDef_1532 M P) := by
  intro z
  rw [hQ]
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨n, rfl⟩ := hden q hq
    exact ⟨n, rfl, (core_arithmetic_iff_lem_748 hM hP).2 hq⟩
  · rintro ⟨n, rfl, hn⟩
    exact ⟨mvpoly_poly_exists_lem_126 M n, (core_arithmetic_iff_lem_748 hM hP).1 hn, rfl⟩

def matrixDef_750 (τ : Matrix (Fin g) (Fin g) ℂ) : (Fin g ⊕ Fin g → ℚ) →+ (Fin g → ℂ) := AddMonoidHom.mk' (convex_measure_exists_lem_240 τ) (matrix_eq_lem_798 τ)

public theorem core_arithmetic_eq_lem_3502 : IsCoreArithmeticEqPred1192 := by
  intro h_step_hyp_15638 _ g M hM τ hEven hτ E _ _ x hx Θ Λ hT h_le_hyp_7142 h_step_hyp_37398
  obtain ⟨-, -, -, -, hinj, -⟩ := h_step_hyp_15638 g M hM τ hEven hτ
  haveI : NeZero (M ^ 2) := ⟨pow_ne_zero _ hM.ne'⟩
  have prop_fld_1538 : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  let h_step_hyp_37956 : AddSubgroup (Fin g ⊕ Fin g → ℚ) := Λ.comap (matrixDef_750 τ)
  have hint : ∀ q ∈ h_step_hyp_37956, ∃ k : Fin g ⊕ Fin g → ℤ, q = fun j => (k j : ℚ) := by
    intro q hq
    obtain ⟨k, hk⟩ := h_le_hyp_7142 _ hq
    refine ⟨k, hinj ?_⟩
    change convex_measure_exists_lem_240 τ q = _ at hk
    rw [hk]
    congr 1
    funext j
    simp
  have h_step_hyp_3228 : ∀ k : Fin g ⊕ Fin g → ℤ, (fun j => (M : ℚ) * k j) ∈ h_step_hyp_37956 := fun k => h_step_hyp_37398 _ ⟨k, rfl⟩
  let PD : AddSubgroup (Fin g ⊕ Fin g → ℚ) :=
    { carrier := {q | ∀ l ∈ h_step_hyp_37956, ∃ k : ℤ, derivDef_2 l q = k}
      zero_mem' := fun l _ => ⟨0, by simp [derivDef_2]⟩
      add_mem' := fun {q q'} hq hq' l hl => by
        obtain ⟨k, hk⟩ := hq l hl
        obtain ⟨k', hk'⟩ := hq' l hl
        exact ⟨k + k', by rw [core_arithmetic_eq_lem_11356, hk, hk']; push_cast; ring⟩
      neg_mem' := fun {q} hq l hl => by
        obtain ⟨k, hk⟩ := hq l hl
        exact ⟨-k, by rw [core_arithmetic_eq_lem_22492, hk]; push_cast; ring⟩ }
  have h_step_hyp_8884 : ∀ k : Fin g ⊕ Fin g → ℤ, (fun j => (M : ℚ) * k j) ∈ PD := by
    intro k l hl
    obtain ⟨l', rfl⟩ := hint l hl
    exact ⟨∑ i, (l' (.inl i) * (M * k (.inr i)) - l' (.inr i) * (M * k (.inl i))), by simp [derivDef_2]⟩
  have h_exists_hyp_270 : ∀ q ∈ h_step_hyp_37956, ∃ n, q = mvpoly_poly_exists_lem_126 M n := by
    intro q hq
    obtain ⟨k, rfl⟩ := hint q hq
    exact ⟨fun j => M * k j, funext fun j => by simp [mvpoly_poly_exists_lem_126]; field_simp⟩
  have h_exists_hyp_42 : ∀ q ∈ PD, ∃ n, q = mvpoly_poly_exists_lem_126 M n := by
    intro q hq
    have hc : ∀ j, ∃ c : ℤ, (M : ℚ) * q j = c := by
      intro j
      cases j with
      | inl i =>
        obtain ⟨k, hk⟩ := hq _ (h_step_hyp_3228 (Pi.single (Sum.inr i) 1))
        have e : derivDef_2 (fun j => (M : ℚ) * ((Pi.single (Sum.inr i) (1 : ℤ) : Fin g ⊕ Fin g → ℤ) j : ℚ)) q =
            -((M : ℚ) * q (Sum.inl i)) := by
          simp [derivDef_2, Pi.single_apply]
        exact ⟨-k, by push_cast; linarith⟩
      | inr i =>
        obtain ⟨k, hk⟩ := hq _ (h_step_hyp_3228 (Pi.single (Sum.inl i) 1))
        have e : derivDef_2 (fun j => (M : ℚ) * ((Pi.single (Sum.inl i) (1 : ℤ) : Fin g ⊕ Fin g → ℤ) j : ℚ)) q =
            (M : ℚ) * q (Sum.inr i) := by
          simp [derivDef_2, Pi.single_apply]
        exact ⟨k, by linarith⟩
    choose c hc using hc
    exact ⟨c, funext fun j => by simp only [mvpoly_poly_exists_lem_126]; rw [← hc j]; field_simp⟩
  refine ⟨coreArithmeticDef_1532 M h_step_hyp_37956, coreArithmeticDef_1532 M PD, ⟨?_, ?_⟩, core_arithmetic_prop_of_matrix_lem_110 hM τ h_step_hyp_3228 h_exists_hyp_270 _ ?_,
    core_arithmetic_prop_of_matrix_lem_110 hM τ h_step_hyp_8884 h_exists_hyp_42 _ ?_⟩
  · rintro a ⟨n, rfl, hn⟩
    obtain ⟨n', h1, h2⟩ := (hT.periods (convex_measure_exists_lem_240 τ (mvpoly_poly_exists_lem_126 M n))).1 (h_le_hyp_7142 _ hn)
    have hnn : n = n' := by
      funext j
      have h3 := congrFun (hinj h1) j
      simp only [mvpoly_poly_exists_lem_126] at h3
      rw [div_left_inj' prop_fld_1538] at h3
      exact_mod_cast h3
    subst hnn
    exact h2
  · intro m
    obtain ⟨n, rfl⟩ : ∃ n, IsSubmoduleIffPred M n = m := ⟨zmodDef_356 m, zmod_eq_lem_1152 m⟩
    rw [core_arithmetic_iff_lem_748 hM h_step_hyp_8884]
    constructor
    · rintro hD a ⟨sum_le_lem_288, rfl, hna⟩
      obtain ⟨l, hl⟩ := hint _ hna
      have h_step_hyp_52752 : sum_le_lem_288 = fun j => (M : ℤ) * l j := by
        funext j
        have h3 := congrFun hl j
        simp only [mvpoly_poly_exists_lem_126] at h3
        rw [div_eq_iff prop_fld_1538] at h3
        have h4 : (sum_le_lem_288 j : ℚ) = M * l j := by rw [h3]; ring
        exact_mod_cast h4
      subst h_step_hyp_52752
      obtain ⟨k, hk⟩ := hD _ (hl ▸ hna)
      exact (hT.pair l n).2 ⟨k, hk⟩
    · intro hfix q hq
      obtain ⟨l, rfl⟩ := hint q hq
      have haG : IsSubmoduleIffPred M (fun j => (M : ℤ) * l j) ∈ coreArithmeticDef_1532 M h_step_hyp_37956 :=
        ⟨_, rfl, by convert hq using 1; funext j; simp [mvpoly_poly_exists_lem_126]; field_simp⟩
      exact (hT.pair l n).1 (hfix _ haG)
  · intro z
    show z ∈ Λ ↔ _
    refine ⟨fun hz => ?_, fun ⟨q, hq, h_step_hyp_57614⟩ => h_step_hyp_57614 ▸ hq⟩
    obtain ⟨k, hk⟩ := h_le_hyp_7142 z hz
    exact ⟨_, show convex_measure_exists_lem_240 τ _ ∈ Λ from hk ▸ hz, hk⟩
  · intro z
    exact ⟨fun ⟨q, h1, h2⟩ => ⟨q, h2, h1⟩, fun ⟨q, h2, h1⟩ => ⟨q, h1, h2⟩⟩

end CoreArithmeticNs2420
end Arithmetic2.AbelianHeights.Dual

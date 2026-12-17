module
public import Proofs.Measure.MeasureGaloisNumberField172
public import Proofs.Measure.MeasureMatrixZmod11
public import Proofs.Matrix.MatrixDetFinsetMem
public import Proofs.Measure.MeasureGaloisNumberFieldLe261
public import Proofs.Measure.MeasureLinIndepZmodEq2
public import Proofs.Measure.MeasureFinsetCard2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace aux_sym_10207.AuxNs214.AuxNs3323

open aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem aux_eq_lem_5719 {R : Type} [CommRing R] {r : ℕ} (s : R) (Z : Fin (r + 1) → R) :
    AuxNs829.aux_sym_8814 s (AuxNs829.aux_sym_8814 (-s) Z) = Z := by
  unfold AuxNs829.aux_sym_8814
  rw [Matrix.mulVec_mulVec, AuxNs829.aux_eq_lem_11843, add_neg_cancel, AuxNs829.aux_eq_lem_9915, Matrix.one_mulVec]

private theorem aux_eq_lem_5656 {R : Type} [CommRing R] {r : ℕ} (s : R) (Z : Fin (r + 1) → R) :
    AuxNs829.aux_sym_8814 (-s) (AuxNs829.aux_sym_8814 s Z) = Z := by
  unfold AuxNs829.aux_sym_8814
  rw [Matrix.mulVec_mulVec, AuxNs829.aux_eq_lem_11843, neg_add_cancel, AuxNs829.aux_eq_lem_9915, Matrix.one_mulVec]

private def aux_sym_10482 {ν Λ R : Type} [CommRing R] {r : ℕ} (s : Λ → R) (h : (Fin (r + 1) × ν) × Λ → R) :
    ((Fin (r + 1) × ν) × Λ → R) ≃ ((ν × Fin (r + 1)) × Λ → R) where
  toFun f y := AuxNs829.aux_sym_8814 (-s y.2) (fun i => f ((i, y.1.1), y.2) + h ((i, y.1.1), y.2)) y.1.2
  invFun g x := AuxNs829.aux_sym_8814 (s x.2) (fun k => g ((x.1.2, k), x.2)) x.1.1 - h x
  left_inv f := by
    funext x
    obtain ⟨⟨i, j⟩, τ⟩ := x
    show AuxNs829.aux_sym_8814 (s τ) (AuxNs829.aux_sym_8814 (-s τ) (fun i => f ((i, j), τ) + h ((i, j), τ))) i - h ((i, j), τ) =
      f ((i, j), τ)
    rw [aux_eq_lem_5719]
    ring
  right_inv g := by
    funext y
    obtain ⟨⟨j, k⟩, τ⟩ := y
    show AuxNs829.aux_sym_8814 (-s τ) (fun i => (AuxNs829.aux_sym_8814 (s τ) (fun k => g ((j, k), τ)) i - h ((i, j), τ)) + h ((i, j), τ)) k =
      g ((j, k), τ)
    simp only [sub_add_cancel]
    rw [aux_eq_lem_5656]

private theorem aux_le_lem_8408 {A B : aux_sym_1797 → Prop} (h : ∀ o, A o → B o) : aux_sym_297 A ≤ aux_sym_297 B :=
  measureReal_mono fun o ho => h o ho

private theorem aux_le_lem_9602 (A B : aux_sym_1797 → Prop) : aux_sym_297 (fun o => A o ∨ B o) ≤ aux_sym_297 A + aux_sym_297 B :=
  measureReal_union_le _ _

private theorem sum_le_lem_379 {ι : Type} [Fintype ι] (A : ι → aux_sym_1797 → Prop) :
    aux_sym_297 (fun o => ∃ i, A i o) ≤ ∑ i, aux_sym_297 (A i) := by
  unfold aux_sym_297
  have hU : {o | ∃ i, A i o} = ⋃ i, {o | A i o} := by
    ext o
    simp
  rw [hU]
  exact measureReal_iUnion_fintype_le _


open Classical in
theorem of_alg_hom_zmod_lem_10 (w : AuxNs1686 L) {P : Nat.Primes} (hP : P ∈ w.aux_sym_5458) {n : ℕ} [NeZero ((P : ℕ) ^ n)] {ν : Type} [Fintype ν]
    [DecidableEq ν] {r q₁ m : ℕ} [NeZero q₁] [NeZero m] (ϖ : 𝓞 L) (X : Fin (r + 1) × ν → aux_sym_1797 → aux_sym_8728 w.D q₁)
    (T : aux_sym_1797 → Fin (r + 1) × ν → aux_sym_8728 w.D m) (Z : ν × Fin (r + 1) → aux_sym_1797 → aux_sym_8728 w.D (q₁ * m))
    (c : (Fin (r + 1) × ν → aux_sym_8728 w.D m) → Fin (r + 1) × ν → 𝓞 L) {ε₁ ε₂ : ℝ}
    (aux_sym_5944 : aux_sym_297 (fun o => ∃ x : Fin (r + 1) × ν,
               ∑ l : Fin (r + 1), (((l : ℕ).choose (x.1 : ℕ) : ℕ) : 𝓞 L) * ϖ ^ ((l : ℕ) - (x.1 : ℕ)) * w.algHomDef_175 1 (Z (x.2, l)) o ≠
                 w.algHomDef_175 1 (X x) o + (q₁ : 𝓞 L) * aux_sym_1850 (w.aux_decl_33 1) (T o x) - ((q₁ * m : ℕ) : 𝓞 L) * c (T o) x) ≤ ε₂)
    (F : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ n))
    (hF : w.algHomZmodDef_5 P n ε₁ F fun x => w.algHomDef_175 1 (X x)) (h_step_33908 : AuxNs2909 (aux_sym_352 (fun o i => F i o) T)) :
    w.algHomZmodDef_5 P n (ε₂ + (r + 1) * ε₁)
      (fun y o => AuxNs829.aux_sym_8814 (-w.aux_sym_3555 P n (y.2 • ϖ)) (fun i => F ((i, y.1.1), y.2) o +
        w.aux_sym_3555 P n (y.2 • ((q₁ : 𝓞 L) * aux_sym_1850 (w.aux_decl_33 1) (T o (i, y.1.1)) -
          ((q₁ * m : ℕ) : 𝓞 L) * c (T o) (i, y.1.1)))) y.1.2)
      fun y => w.algHomDef_175 1 (Z y) := by
  let ρ : ((ν × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) ≃
      ((Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) :=
    Equiv.arrowCongr (Equiv.prodCongr (Equiv.prodComm _ _) (Equiv.refl _)) (Equiv.refl _)
  refine ⟨?_, ?_⟩
  · have h_step_45126 := AuxNs2909.aux_sym_4519 h_step_33908 fun t => (aux_sym_10482 (fun τ => w.aux_sym_3555 P n (τ • ϖ))
      (fun x => w.aux_sym_3555 P n (x.2 • ((q₁ : 𝓞 L) * aux_sym_1850 (w.aux_decl_33 1) (t x.1) -
        ((q₁ * m : ℕ) : 𝓞 L) * c t x.1)))).trans ρ
    have h1 := aux_sym_1069.aux_lem_17925 (AuxNs2909.aux_decl_90 h_step_45126) ρ.symm
    convert h1 using 1
    · funext o
      simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
      rfl
    all_goals first | rfl | (classical exact inferInstance)
  · rintro ⟨j, k⟩ τ'
    have aux_sym_1276 : ∀ a : ℕ, τ' • (a : 𝓞 L) = a := fun a => by
      first
        | simp
        | (rw [← nsmul_one, smul_comm, smul_one])
        | exact map_natCast (MulSemiringAction.toRingHom _ (𝓞 L) τ') a
    have aux_sym_5406 : ∀ (a : 𝓞 L) (e : ℕ), w.aux_sym_3555 P n (a ^ e) = w.aux_sym_3555 P n a ^ e := fun a e => by
      rw [w.aux_lem_6856 hP, w.aux_lem_6856 hP, map_pow]
    have hε₁ : 0 ≤ ε₁ := le_trans measureReal_nonneg (hF.2 (0, j) τ')
    refine (aux_le_lem_8408 (B := fun o => (∃ x : Fin (r + 1) × ν,
          ∑ l : Fin (r + 1), (((l : ℕ).choose (x.1 : ℕ) : ℕ) : 𝓞 L) * ϖ ^ ((l : ℕ) - (x.1 : ℕ)) *
              w.algHomDef_175 1 (Z (x.2, l)) o ≠
            w.algHomDef_175 1 (X x) o + (q₁ : 𝓞 L) * aux_sym_1850 (w.aux_decl_33 1) (T o x) - ((q₁ * m : ℕ) : 𝓞 L) * c (T o) x) ∨
        ∃ i : Fin (r + 1), F ((i, j), τ') o ≠ w.aux_sym_3555 P n (τ' • w.algHomDef_175 1 (X (i, j)) o)) ?_).trans ?_
    · intro o aux_sym_8036
      by_contra hc
      push_neg at hc
      obtain ⟨hfr, hFi⟩ := hc
      apply aux_sym_8036
      have key : AuxNs829.aux_sym_8814 (w.aux_sym_3555 P n (τ' • ϖ)) (fun l => w.aux_sym_3555 P n (τ' • w.algHomDef_175 1 (Z (j, l)) o)) =
          fun i => F ((i, j), τ') o + w.aux_sym_3555 P n (τ' • ((q₁ : 𝓞 L) * aux_sym_1850 (w.aux_decl_33 1) (T o (i, j)) -
            ((q₁ * m : ℕ) : 𝓞 L) * c (T o) (i, j))) := by
        funext i
        rw [AuxNs829.sum_lem_137]
        beta_reduce
        rw [hFi i, ← map_add, ← smul_add, ← add_sub_assoc, ← hfr (i, j)]
        dsimp only
        rw [Finset.smul_sum, map_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [smul_mul', smul_mul', w.aux_eq_lem_5339 hP, w.aux_eq_lem_5339 hP, smul_pow', aux_sym_1276, w.zmod_eq_lem_144 hP, aux_sym_5406]
      show AuxNs829.aux_sym_8814 (-w.aux_sym_3555 P n (τ' • ϖ)) (fun i => F ((i, j), τ') o + w.aux_sym_3555 P n (τ' • ((q₁ : 𝓞 L) *
          aux_sym_1850 (w.aux_decl_33 1) (T o (i, j)) - ((q₁ * m : ℕ) : 𝓞 L) * c (T o) (i, j)))) k =
        w.aux_sym_3555 P n (τ' • w.algHomDef_175 1 (Z (j, k)) o)
      rw [← key, aux_eq_lem_5656]
    · refine (aux_le_lem_9602 _ _).trans (add_le_add aux_sym_5944 ?_)
      refine (sum_le_lem_379 _).trans ?_
      calc ∑ i : Fin (r + 1), aux_sym_297 (fun o => F ((i, j), τ') o ≠ w.aux_sym_3555 P n (τ' • w.algHomDef_175 1 (X (i, j)) o))
          ≤ ∑ _i : Fin (r + 1), ε₁ := Finset.sum_le_sum fun i _ => hF.2 (i, j) τ'
        _ = (r + 1) * ε₁ := by simp [Finset.sum_const, nsmul_eq_mul]

end aux_sym_10207.AuxNs214.AuxNs3323

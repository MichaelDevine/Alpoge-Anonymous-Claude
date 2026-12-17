module

public import Proofs.Matrix.MatrixSubmoduleLog4
public import Proofs.General.EnnrealEq2

@[expose] public section

open scoped BigOperators ENNReal
noncomputable section
namespace aux_sym_4249
namespace AuxNs3892
open aux_sym_279 AuxStruct26.Sub Matrix
variable {A : aux_sym_279} (d : AuxNs273 A) {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Fintype κ]
  {S₀ : A.M.Sub ι} {S' : A.M.Sub ι'} {t : Matrix Unit ι ℚ} {U U' : A.M.Sub Unit}

theorem aux_lem_16520 (h₀ : A.AuxNs457 S₀) (hU : A.AuxNs457 U) : A.AuxNs457 (S₀ ⊓ U.aux_sym_254 t) :=
  aux_lem_2807 h₀ (of_matrix_lem_107 t hU)
theorem aux_eq_lem_12119 (ht : (S₀.map t : A.M.Sub Unit) = ⊤) (U : A.M.Sub Unit) :
    (S₀ ⊓ U.aux_sym_254 t).map t = U := by
  rw [eq_of_matrix_lem_378, ht, top_inf_eq]
theorem log_card_le_lem_99 (h₀ : A.AuxNs457 S₀) (ht : (S₀.map t : A.M.Sub Unit) = ⊤) (hU : A.AuxNs457 U)
    {q : ℚ} (hq : 0 < q)
    (hn : matrixDef_16 t q) : |d.aux_decl_785 S₀ t U - (d.matrixLogDef_4 S₀ t - d.matrixLogDef_4 (aux_decl_764 S₀ U) (fromCols t (q • 1)) +
      aux_sym_3844.aux_sym_6360 U * Real.log q)| ≤ 3 * aux_sym_9945 (2 * Fintype.card ι + 1) := by
  classical
  unfold AuxNs273.aux_decl_785
  have hq₀ := hq.ne'
  have hq' : (0 : ℝ) < q := Rat.cast_pos.2 hq
  have hc : (-q⁻¹ : ℚ) ≠ 0 := by simp [hq₀]
  set K := aux_decl_764 S₀ U ⊓ AuxStruct26.Sub.aux_sym_254 (fromCols t (q • (1 : Matrix Unit Unit ℚ))) ⊥
  have h_step_12309 := aux_lem_16520 (t := t) h₀ hU
  have hV₁ : ((S₀ ⊓ U.aux_sym_254 t).map ((-q⁻¹) • t) : A.M.Sub Unit) = U := by
    rw [eq_of_matrix_lem_555 hc.isUnit, aux_eq_lem_12119 ht]
  have ker : ∀ x ∈ K.1, aux_sym_47 A.M.W t (fun i => x (.inl i)) = -(q • fun k => x (.inr k)) :=
    fun x hx => eq_neg_of_add_eq_zero_left (by simpa [aux_sym_573, aux_eq_lem_12521] using hx.2)
  have hK₁ : (K.map (fromCols (0 : Matrix Unit ι ℚ) 1) : A.M.Sub Unit) = U := by
    refine le_antisymm ?_ fun u hu => ?_
    · rintro _ ⟨x, hx, rfl⟩
      rw [aux_sym_573, aux_sym_2933, aux_sym_324, zero_add]; exact hx.1.2
    · obtain ⟨x, hx, e⟩ : -(q • u) ∈ (S₀.map t).1 := ht ▸ aux_lem_554 _
      exact ⟨Sum.elim x u, ⟨⟨hx, hu⟩, aux_sym_334.2 (by simp [aux_sym_573, aux_eq_lem_12521, e])⟩,
        by simp [aux_sym_573]⟩
  have m₁ := aux_lem_28698 d h_step_12309 (of_matrix_lem_83 (aux_lem_33532 h₀ hU) _) (t := (-q⁻¹) • t)
    (t' := fromCols (0 : Matrix Unit ι ℚ) 1) (g := fromCols 1 0)
    (fun k j => by rcases j with i | _; exacts [by simpa using aux_sym_11026 k i, by simp])
    (by
      rintro _ ⟨x, hx, rfl⟩
      rw [aux_sym_573, aux_sym_324, aux_sym_2933, add_zero]
      exact ⟨hx.1.1, iff_of_matrix_lem.2 (by rw [ker x hx]; exact U.1.neg_mem (U.1.smul_mem q hx.1.2))⟩)
    (fun x hx => aux_sym_334.2 (by
      simp only [eq_of_matrix_lem_242, aux_sym_10662, aux_sym_573, aux_sym_324, aux_sym_2933, add_zero, zero_add, aux_eq_lem_12521]
      rw [ker x hx]; simp [smul_smul, hq₀]))
    (hK₁.trans hV₁.symm)
  have m₂ := aux_lem_28698 d (of_matrix_lem_83 (aux_lem_33532 h₀ hU) _) h_step_12309 (t := fromCols (0 : Matrix Unit ι ℚ) 1)
    (t' := (-q⁻¹) • t) (g := fromRows 1 ((-q⁻¹) • t))
    (fun j i => by
      rcases j with k | u
      · simpa using aux_sym_11026 k i
      · simpa [abs_mul, abs_of_pos hq', inv_mul_le_iff₀ hq'] using hn u i)
    (by
      rintro _ ⟨x, hx, rfl⟩
      rw [aux_sym_7577, aux_sym_324, aux_eq_lem_12521]
      refine ⟨⟨hx.1, U.1.smul_mem _ hx.2⟩, iff_of_matrix_lem.2 (aux_sym_334.2 ?_)⟩
      rw [aux_sym_573, aux_eq_lem_12521, aux_sym_324]
      change aux_sym_47 A.M.W t x + q • ((-q⁻¹) • aux_sym_47 A.M.W t x) = 0
      rw [smul_smul, mul_neg, mul_inv_cancel₀ hq₀, neg_one_smul, add_neg_cancel])
    (fun x _ => aux_sym_334.2 (by simp [Matrix.fromCols_mul_fromRows]))
    (hV₁.trans hK₁.symm)
  have aux_sym_10448 := d.log_eq_of_matrix_lem_2 h_step_12309 t hc
  rw [aux_eq_lem_12119 ht, Rat.cast_neg, Rat.cast_inv, abs_neg, abs_inv, abs_of_pos hq', Real.log_inv] at aux_sym_10448
  have := d.matrix_eq_lem_133 h₀ hU t (q • (1 : Matrix Unit Unit ℚ)) (ht ▸ le_top)
  have := aux_le_lem_949 (2 * Fintype.card ι + 1)
  rw [Fintype.card_sum, Fintype.card_unit] at m₁ m₂
  ring_nf at m₁ m₂ ⊢
  rw [abs_le]
  constructor <;> linarith
theorem log_card_le_of_matrix_lem_7 (h₀ : A.AuxNs457 S₀) (hS' : A.AuxNs457 S') {t' : Matrix Unit ι' ℚ}
    {g : Matrix ι ι' ℚ} {q : ℚ} (hq : q ≠ 0)
    (hg : matrixDef_16 g 1) (h₁ : (S'.map g : A.M.Sub ι) ≤ S₀)
    (h₂ : S' ≤ AuxStruct26.Sub.aux_sym_254 (t' - q • (t * g)) ⊥) :
    d.matrixLogDef_4 S' t' ≤ d.aux_decl_785 S₀ t (S'.map t') + aux_sym_3844.aux_sym_6360 (M := A.M) (S'.map t') * Real.log |(q : ℝ)| +
      3 * aux_sym_9945 (Fintype.card ι + Fintype.card ι') := by
  unfold AuxNs273.aux_decl_785
  set V : A.M.Sub Unit := S'.map t'
  have h_step_12309 : A.AuxNs457 (S₀ ⊓ V.aux_sym_254 t) := aux_lem_16520 h₀ (of_matrix_lem_316 t' hS')
  have e : ∀ b ∈ S'.1, aux_sym_47 A.M.W t' b = q • aux_sym_47 A.M.W t (aux_sym_47 A.M.W g b) := fun b hb => by
    have := aux_sym_334.1 (iff_of_matrix_lem.1 (h₂ hb))
    rwa [eq_of_matrix_lem_242, aux_eq_lem_12521, aux_sym_10662, sub_eq_zero] at this
  have h₁' : (S'.map g : A.M.Sub ι) ≤ S₀ ⊓ V.aux_sym_254 t := by
    rintro _ ⟨b, hb, rfl⟩
    exact ⟨h₁ ⟨b, hb, rfl⟩, iff_of_matrix_lem.2 (by
      simpa [e b hb, smul_smul, hq] using V.1.smul_mem q⁻¹ ⟨b, hb, rfl⟩)⟩
  have h₂' : S' ≤ AuxStruct26.Sub.aux_sym_254 (t' - (q • t) * g) ⊥ := by rwa [Matrix.smul_mul]
  have h₃ : V = (S₀ ⊓ V.aux_sym_254 t).map (q • t) := by
    rw [eq_of_matrix_lem_555 hq.isUnit, eq_of_matrix_lem_378]
    refine (inf_eq_right.2 ?_).symm
    rintro _ ⟨b, hb, rfl⟩
    exact ⟨q • aux_sym_47 A.M.W g b, S₀.1.smul_mem q (h₁ ⟨b, hb, rfl⟩), by rw [map_smul, e b hb]⟩
  have m := aux_lem_28698 d h_step_12309 hS' hg h₁' h₂' h₃
  rw [d.log_eq_of_matrix_lem_2 h_step_12309 t hq, ← eq_of_matrix_lem_555 hq.isUnit, ← h₃] at m
  linarith [aux_le_lem_949 (Fintype.card ι + Fintype.card ι')]

theorem matrix_lem_48 [DecidableEq ι] (ℓ : Nat.Primes) (X X' : A.M.Sub ι) :
    A.matrixEnnrealNnrealDef_2 ℓ (fromCols (1 : Matrix ι ι ℤ) 1) (aux_decl_764 X X') =
      (A.pl ℓ).T.rel (A.aux_sym_2528 ℓ (X ⊔ X')) (A.aux_sym_2528 ℓ X ⊔ A.aux_sym_2528 ℓ X') := by
  have hc : aux_sym_9362 ℚ (fromCols (1 : Matrix ι ι ℤ) (1 : Matrix ι ι ℤ)) =
      fromCols (1 : Matrix ι ι ℚ) (1 : Matrix ι ι ℚ) := by
    ext i (j | j) <;> simp [aux_sym_9362, Matrix.one_apply]
  unfold matrixEnnrealNnrealDef_2
  rw [hc, matrix_eq_lem_72, AuxStruct26.Sub.aux_lem_78, AuxStruct26.Sub.aux_lem_78, A.fld_2377, matrix_eq_lem_72, AuxStruct26.Sub.aux_lem_78,
    AuxStruct26.Sub.aux_lem_78]
private theorem le_of_ennreal_nnreal_lem {x₁ x₂ u w v X₁ X₂ Y₂ Y₃ : ℝ≥0∞} (h₁ : x₁ + x₂ = u + w)
    (h₂ : v + u = X₁ + X₂) (h₃ : X₂ ≤ Y₃) (h₄ : w ≤ Y₂) : x₁ + x₂ + v ≤ X₁ + Y₂ + Y₃ := by
  rw [h₁, add_right_comm, add_comm u, h₂, add_right_comm]
  exact add_le_add (add_le_add le_rfl h₄) h₃
theorem matrix_le_lem_56 [DecidableEq ι] [DecidableEq κ] (ℓ : Nat.Primes) (s : Matrix κ ι ℤ)
    {X X' : A.M.Sub ι}
    (h : aux_sym_4418 s (X ⊓ X') = aux_sym_4418 s X ⊓ aux_sym_4418 s X') :
    A.matrixEnnrealNnrealDef_2 ℓ s X + A.matrixEnnrealNnrealDef_2 ℓ s X' +
        A.matrixEnnrealNnrealDef_2 ℓ (fromCols (1 : Matrix κ κ ℤ) 1) (aux_decl_764 (aux_sym_4418 s X) (aux_sym_4418 s X')) ≤
      A.matrixEnnrealNnrealDef_2 ℓ s (X ⊔ X') + A.matrixEnnrealNnrealDef_2 ℓ s (X ⊓ X') +
        A.matrixEnnrealNnrealDef_2 ℓ (fromCols (1 : Matrix ι ι ℤ) 1) (aux_decl_764 X X') := by
  rw [matrix_lem_48, matrix_lem_48]
  unfold matrixEnnrealNnrealDef_2
  have hA := A.aux_sym_6195 ℓ s X
  have hB := A.aux_sym_6195 ℓ s X'
  have htop : AuxStruct26.Sub.map (aux_sym_9362 ℚ s) (X ⊔ X') = aux_sym_4418 s X ⊔ aux_sym_4418 s X' := AuxStruct26.Sub.of_matrix_lem_4 _ _ _
  have e₂ := (A.pl ℓ).T.rel_add (aux_lem_91 s ((A.aux_sym_2528 ℓ).monotone.le_map_sup X X'))
    (A.aux_sym_6195 ℓ s (X ⊔ X'))
  have e₃ := (A.pl ℓ).T.aux_le_lem_1306 s (A.aux_sym_2528 ℓ (X ⊔ X')) (A.aux_sym_2528 ℓ X ⊔ A.aux_sym_2528 ℓ X')
  rw [htop] at e₂
  rw [AuxStruct26.Sub.of_matrix_lem_4 s (A.aux_sym_2528 ℓ X)] at e₂ e₃
  rw [htop]
  refine le_of_ennreal_nnreal_lem ((A.pl ℓ).T.aux_eq_lem_11512 hA hB)
    (((A.pl ℓ).T.rel_add (sup_le_sup hA hB) ((A.aux_sym_2528 ℓ).monotone.le_map_sup _ _)).symm.trans e₂)
    e₃ ?_
  rw [show AuxStruct26.Sub.map (aux_sym_9362 ℚ s) (X ⊓ X') = _ from h, aux_eq_lem_9675]
  exact (A.pl ℓ).T.aux_le_lem_9646 _ (le_inf (aux_lem_91 s ((A.aux_sym_2528 ℓ).monotone inf_le_left))
    (aux_lem_91 s ((A.aux_sym_2528 ℓ).monotone inf_le_right)))
include d in
theorem log_sum_le_of_matrix_lem_2 [DecidableEq ι] [DecidableEq κ] (s : Matrix κ ι ℤ) {X X' : A.M.Sub ι}
    (hX : A.AuxNs457 X)
    (hX' : A.AuxNs457 X') (h : aux_sym_4418 s (X ⊓ X') = aux_sym_4418 s X ⊓ aux_sym_4418 s X') :
    A.aux_sym_358 s X + A.aux_sym_358 s X' + ∑' ℓ : Nat.Primes, Real.log ℓ * A.auxDef_9267 ℓ (aux_sym_4418 s X) (aux_sym_4418 s X') ≤
      A.aux_sym_358 s (X ⊔ X') + A.aux_sym_358 s (X ⊓ X') +
        ∑' ℓ : Nat.Primes, Real.log ℓ * A.auxDef_9267 ℓ X X' := by
  have n₁ := d.summable s X hX
  have n₂ := d.summable s X' hX'
  have n₃ := d.summable (fromCols (1 : Matrix κ κ ℤ) (1 : Matrix κ κ ℤ)) _
    (aux_lem_33532 (of_matrix_lem_316 (aux_sym_9362 ℚ s) hX) (of_matrix_lem_316 (aux_sym_9362 ℚ s) hX'))
  have n₄ := d.summable s _ (aux_lem_28282 hX hX')
  have h_step_18959 := d.summable s _ (aux_lem_2807 hX hX')
  have h_step_16489 := d.summable (fromCols (1 : Matrix ι ι ℤ) (1 : Matrix ι ι ℤ)) _ (aux_lem_33532 hX hX')
  simp only [matrix_eq_lem_88]
  unfold aux_sym_279.aux_sym_358
  refine hasSum_le (fun ℓ => ?_)
    (((log_of_matrix_lem n₁).hasSum.add (log_of_matrix_lem n₂).hasSum).add (log_of_matrix_lem n₃).hasSum)
    (((log_of_matrix_lem n₄).hasSum.add (log_of_matrix_lem h_step_18959).hasSum).add (log_of_matrix_lem h_step_16489).hasSum)
  have r := ENNReal.toReal_mono (by simp [aux_ne_lem_227, n₄, h_step_18959, h_step_16489]) (matrix_le_lem_56 ℓ s h)
  simp [ENNReal.toReal_add, aux_ne_lem_227, n₁, n₂, n₃, n₄, h_step_18959, h_step_16489] at r
  simp only [eq_of_matrix_lem_838]
  nlinarith [mul_le_mul_of_nonneg_left r (Real.log_natCast_nonneg ℓ)]
theorem eq_of_matrix_lem_571 (t : Matrix κ ι ℚ) (X : A.M.Sub ι) : aux_sym_4418 (aux_sym_4669 t) X = X.map t := by
  have h : (matrixProdDef_7 t : ℚ) ≠ 0 := by exact_mod_cast (lt_of_matrix_lem_8 t).ne'
  rw [aux_sym_4418, eq_of_matrix_lem_804, eq_of_matrix_lem_555 h.isUnit]
theorem log_eq_lem_18 (ht : (S₀.map t : A.M.Sub Unit) = ⊤) (U : A.M.Sub Unit) :
    d.aux_decl_785 S₀ t U + d.deg U = d.deg (S₀ ⊓ U.aux_sym_254 t) - d.deg (S₀ ⊓ AuxStruct26.Sub.aux_sym_254 t ⊥) +
      A.aux_sym_358 (aux_sym_4669 t) (S₀ ⊓ U.aux_sym_254 t) - aux_sym_3844.aux_sym_6360 U * Real.log (matrixProdDef_7 t) := by
  have h : (matrixProdDef_7 t : ℚ) ≠ 0 := by exact_mod_cast (lt_of_matrix_lem_8 t).ne'
  have aux_sym_5181 : aux_decl_255 (aux_sym_4669 t) (S₀ ⊓ U.aux_sym_254 t) = S₀ ⊓ AuxStruct26.Sub.aux_sym_254 t ⊥ := by
    rw [aux_decl_255, eq_of_matrix_lem_804, eq_of_matrix_lem_911 h.isUnit, inf_assoc, ← eq_of_matrix_lem_9,
      inf_eq_right.2 bot_le]
  unfold AuxNs273.aux_decl_785 AuxNs273.matrixLogDef_4 AuxNs273.aux_sym_10069
  rw [aux_sym_5181, eq_of_matrix_lem_571, aux_eq_lem_12119 ht]
  ring
theorem log_card_le_lem_114 (h₀ : A.AuxNs457 S₀) (ht : (S₀.map t : A.M.Sub Unit) = ⊤)
    (hU : A.AuxNs457 U) (hU' : A.AuxNs457 U') :
    (d.aux_decl_785 S₀ t U + d.deg U) + (d.aux_decl_785 S₀ t U' + d.deg U') +
        ∑' ℓ : Nat.Primes, Real.log ℓ * A.auxDef_9267 ℓ U U' - 4 * Fintype.card ι ≤
      (d.aux_decl_785 S₀ t (U ⊔ U') + d.deg (U ⊔ U')) + (d.aux_decl_785 S₀ t (U ⊓ U') + d.deg (U ⊓ U')) := by
  classical
  have h_step_53111 := aux_lem_16520 (t := t) h₀ hU
  have h_step_30618 := aux_lem_16520 (t := t) h₀ hU'
  have hsup : S₀ ⊓ (U ⊔ U').aux_sym_254 t = (S₀ ⊓ U.aux_sym_254 t) ⊔ (S₀ ⊓ U'.aux_sym_254 t) := by
    refine le_antisymm (fun x hx => ?_)
      (_root_.sup_le (inf_le_inf_left _ (aux_lem_427 _ le_sup_left))
        (inf_le_inf_left _ (aux_lem_427 _ le_sup_right)))
    obtain ⟨u, hu, u', hu', e⟩ := Submodule.mem_sup.1 hx.2
    obtain ⟨y, hy, aux_sym_5223⟩ : u ∈ (S₀.map t).1 := ht ▸ aux_lem_554 u
    refine Submodule.mem_sup.2 ⟨y, ⟨hy, ?_⟩, x - y, ⟨S₀.1.sub_mem hx.1 hy, ?_⟩, add_sub_cancel y x⟩
    · refine iff_of_matrix_lem.2 ?_
      rw [aux_sym_5223]; exact hu
    · refine iff_of_matrix_lem.2 ?_
      rw [map_sub, aux_sym_5223, ← e, add_sub_cancel_left]; exact hu'
  have hinf : S₀ ⊓ (U ⊓ U').aux_sym_254 t = (S₀ ⊓ U.aux_sym_254 t) ⊓ (S₀ ⊓ U'.aux_sym_254 t) := by
    rw [eq_of_matrix_lem_9, inf_inf_distrib_left]
  have iX : ∀ V, aux_sym_4418 (aux_sym_4669 t) (S₀ ⊓ V.aux_sym_254 t) = V := fun V => by rw [eq_of_matrix_lem_571, aux_eq_lem_12119 ht]
  have tm := log_sum_le_of_matrix_lem_2 d (aux_sym_4669 t) h_step_53111 h_step_30618 (by rw [← hinf, iX, iX, iX])
  rw [iX, iX] at tm
  have sl := d.aux_lem_171 h_step_53111 h_step_30618
  have aux_sym_6360 := congrArg (· * Real.log (matrixProdDef_7 t)) (aux_sym_3844.aux_eq_lem_14465 U U')
  simp only [log_eq_lem_18 d ht, hsup, hinf]
  nlinarith
end AuxNs3892
end aux_sym_4249

import Proofs.Scheme.SchemeNumberFieldPlace6
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLe28
import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation29

noncomputable section

namespace aux_sym_5167.AuxNs6225.aux_sym_3661

open Module AuxNs6291 NumberField AuxNs5946 AuxNs9 IsDedekindDomain
open scoped Classical

def auxDef_7751 : Prop := ∀ g d : ℕ, 2 ≤ g → ∃ B : ℝ, ∀ (m : ℕ) (ε : ℝ), 2 ≤ m → 0 < ε → ∃ A A' : ℝ, ∀ (F : Type) [Field F]
  [NumberField F] (C : AuxNs2369 F) (S : Finset (HeightOneSpectrum (𝓞 F))) (r : HeightOneSpectrum (𝓞 F) → ℝ),
  finrank ℚ F ≤ d → C.aux_sym_2928 = g → C.finsetDef_191 S →
  (∀ l ∈ S, 2 * g - 2 ≤ r l ∨ ∃ s, schemeLocalRingFinsetDef C (l.valuation F).valuationSubring s ∧ aux_sym_2102 g s ≤ r l) → ∃ V : ℝ,
    V ≤ B * (∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) + Real.log |(discr F : ℝ)|) + A' ∧ (∀ h ∈ aux_sym_5639 C 1, V ≤ h) ∧
    V + (m * (m - 1) / 2 * (∑ l ∈ S, (r l + 2 * ε) * Real.log (Ideal.absNorm l.asIdeal) +
      (2 * g - 2 + ε) * Real.log |(discr F : ℝ)|) + A) ∈ aux_sym_5639 C m

theorem aux_sym_7738 {F : Type} [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F)))
    (r : HeightOneSpectrum (𝓞 F) → ℝ) : ∃ R : FinitePlace F →₀ ℝ,
      (∀ l, R l = if l.maximalIdeal ∈ S then r l.maximalIdeal else 0) ∧
      R.sum (fun l k => k * aux_sym_225 l) = ∑ l ∈ S, r l * Real.log (Ideal.absNorm l.asIdeal) := by
  refine ⟨.onFinset (S.image FinitePlace.mk) (fun l => if l.maximalIdeal ∈ S then r l.maximalIdeal else 0) fun l hl =>
    Finset.mem_image.2 ⟨_, by_contra fun h => hl (if_neg h), FinitePlace.mk_maximalIdeal l⟩, fun l => rfl, ?_⟩
  rw [Finsupp.onFinset_sum _ (fun _ => by simp), Finset.sum_image fun a _ b _ h => FinitePlace.mk_eq_iff.1 h]
  exact Finset.sum_congr rfl fun l hl => by simp [aux_sym_225, FinitePlace.maximalIdeal_mk, hl]

theorem aux_lem_348 (pl : AuxNs1230) (h_step_27925 : Scheme.numberFieldDef_41) (h_step_45346 : ringHomComplexDef_55) (h_step_19766 : auxDef_82) (h_step_39148 : Base)
    (h_step_15425 : placeFinsetSumDef) (h_step_14043 : AuxNs447) (h_step_39847 : AuxNs303) (h_step_2826 : AuxStruct29.auxDef_11366)
    (hSP : ∀ g, 2 ≤ g → AuxNs2369.numberFieldMvpolyFinrankDef_65 g) (h_step_43326 : numberFieldPlaceMatrixDef_25) : auxDef_7751 := by
  intro g d hg
  obtain ⟨n, h_step_7104, aux_sym_2720⟩ := hSP g hg d
  obtain ⟨N₀, A₀, hfb⟩ := h_step_43326 g n hg
  obtain ⟨h_step_35877, h_step_33148, h_step_36781⟩ := h_step_2826 g ((N₀ + 1) ^ 2)
  refine ⟨h_step_35877 * (|A₀| * |h_step_7104|), fun m ε hm hε => ?_⟩
  obtain ⟨J, aux_sym_5952⟩ := aux_decl_82 hg hε
  have hpa : |h_step_7104| + 1 ≠ 0 := by positivity
  have h_step_38817 : (|A₀| + 1) * (|h_step_7104| + 1) ≠ 0 := by positivity
  have he1 : ε / (4 * (|h_step_7104| + 1)) * (|h_step_7104| + 1) = ε / 4 := by field_simp
  have aux_sym_5187 : ε / (4 * ((|A₀| + 1) * (|h_step_7104| + 1))) * ((|A₀| + 1) * (|h_step_7104| + 1)) = ε / 4 := by
    field_simp
  have h_step_3207 : 0 < ε / (4 * (|h_step_7104| + 1)) := by positivity
  have h_step_3433 : 0 < ε / (4 * ((|A₀| + 1) * (|h_step_7104| + 1))) := by positivity
  obtain ⟨h_step_24967, h_step_5610⟩ := hfb J d m _ hm h_step_3207
  obtain ⟨aux_sym_8442, hc⟩ := h_step_39847 N₀ g _ h_step_3433
  refine ⟨(m : ℝ) * ((m : ℝ) - 1) / 2 * ε + ε * d + d * |aux_sym_8442| + d * |h_step_24967|,
    h_step_35877 * (|A₀| * |h_step_7104| + |A₀| * d + d) + d * |aux_sym_8442|, ?_⟩
  intro F _ _ C S r hd hgen h_step_52168 hS
  obtain ⟨z, G, aux_sym_7039, h_step_43670⟩ := aux_sym_2720 F C S hd hgen h_step_52168
  obtain ⟨K, _, _, _, _, j, P, h_step_54397, h_step_38034, hH, h_step_8519, aux_sym_8683⟩ := h_step_39148 F C n z G aux_sym_7039
  have hg' : aux_sym_2928 aux_sym_7787 K = g := h_step_38034.trans hgen
  obtain ⟨Y, s, b, V, h_step_52623, h_step_28774, h_step_4412, hvol⟩ := h_step_5610 F K P hd hg'
  have h_step_52333 : P.AuxNs243 F Y.x := h_step_52623.rat
  have hcmp := hc F K C j h_step_54397 n P Y s b V aux_sym_8683 h_step_52623 h_step_4412
  have hg2 : 2 ≤ aux_sym_2928 aux_sym_7787 K := hg' ▸ hg
  have h_step_23571 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h_step_47789 : (finrank ℚ F : ℝ) ≤ d := by exact_mod_cast hd
  have hL : 0 ≤ ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) :=
    Finset.sum_nonneg fun l _ => Real.log_natCast_nonneg _
  have hD : 0 ≤ Real.log |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact Real.log_intCast_nonneg _
  obtain ⟨R, h_step_24145, h_step_41954⟩ := aux_sym_7738 S fun l => r l + ε
  have h_step_44942 : ∀ l, AuxNs1701 P Y g l J (R l) := fun l => by
    have link := fun s h => hg' ▸ h_step_15425 F K C j h_step_54397 n P Y l s hg2 aux_sym_8683 h_step_52333 h
    rw [h_step_24145]
    split_ifs with hl
    · rcases hS _ hl with h | ⟨s, hs, h⟩
      · exact .inl (by linarith)
      · obtain ⟨ν, m, h1, h2, h3, h4⟩ := link s hs
        obtain ⟨κ, rfl, aux_sym_5555, aux_sym_3657⟩ := aux_sym_5952 ν m s h1 h2 h3
        exact .inr ⟨κ, aux_lem_7680 h4 aux_sym_5555, by linarith⟩
    · obtain ⟨ν, m, -, h2, h3, h4⟩ := link _ (aux_lem_21781 (h_step_27925 F C _ (AuxNs5753.aux_lem_149 _) (h_step_52168 _ hl)))
      exact of_finset_sum_lem_6 J h4 h2 (by simpa using h3)
  have hQ : finrank ℚ F * P.H ≤ |h_step_7104| * (∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) + Real.log |(discr F : ℝ)| + 1) := by
    unfold AuxNs2369.bound at h_step_43670
    have h1 := mul_le_mul_of_nonneg_right (le_abs_self h_step_7104) hL
    have h2 := mul_le_mul_of_nonneg_right (le_abs_self h_step_7104) hD
    have h3 := le_abs_self h_step_7104
    linarith
  have hb := h_step_28774.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))
  have aux_sym_989 : 0 ≤ ht b := (pl.part.1 _ _ b b fun j => .inr (.inr ⟨j, rfl⟩)).1
  refine ⟨_, ?_, fun h hh => sub_le_iff_le_add.2 (hcmp h hh), ?_⟩
  · have c1 := mul_le_mul_of_nonneg_left (h_step_36781 K Y s b V h_step_52623.branch (by
      have := h_step_52623.le
      have := Nat.mul_le_mul (show s ≤ N₀ by omega) (show aux_sym_377 Y ≤ N₀ by omega)
      rw [AuxStruct29.AuxNs3805]
      nlinarith) h_step_4412) h_step_23571.le
    have c2 := mul_le_mul_of_nonneg_left hb h_step_23571.le
    have aux_sym_10146 := mul_le_mul_of_nonneg_left hQ (abs_nonneg A₀)
    have aux_sym_10046 := mul_le_mul_of_nonneg_left h_step_47789 (abs_nonneg A₀)
    have aux_sym_4544 : h_step_35877 * (finrank ℚ F * (ht b + 1)) ≤ h_step_35877 * (|A₀| * (|h_step_7104| * (∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) +
        Real.log |(discr F : ℝ)| + 1)) + |A₀| * d + d) := mul_le_mul_of_nonneg_left (by linarith) h_step_33148
    have aux_sym_6327 := mul_le_mul h_step_47789 (neg_le_abs aux_sym_8442)
    have aux_sym_6317 := (mul_le_mul_of_nonneg_left (neg_le_abs aux_sym_8442) h_step_23571.le).trans (mul_le_mul_of_nonneg_right h_step_47789 (abs_nonneg _))
    have aux_sym_4986 := mul_nonneg h_step_23571.le (mul_nonneg h_step_3433.le aux_sym_989)
    linarith
  intro E _ _ _ C' p hp
  have : Algebra.IsAlgebraic ℚ E := NumberField.isAlgebraic E
  have : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  let φ : E →ₐ[F] aux_sym_7787 := IsAlgClosed.lift
  let _ : Algebra E aux_sym_7787 := φ.toRingHom.toAlgebra
  have hcomp : ∀ a : F, up (algebraMap F E a) = up a := fun a => φ.commutes a
  obtain ⟨j', h_step_36683, h_step_32952⟩ := h_step_14043 F K C j h_step_54397 n P aux_sym_8683 E C' p hcomp hp
  have h_step_32655 : ∀ y, P.AuxNs243 F y → P.AuxNs243 E y := fun y hy γ _ => hy γ fun a => γ.commutes a
  have h_step_28428 : ∀ y, P.AuxNs243 F y → y ∈ Set.range j' := fun y hy => (h_step_32952 y).1 (h_step_32655 y hy)
  refine (h_step_19766 E K C' j' h_step_36683 Y m _ (h_step_28428 _ h_step_52333) (by omega)).2 ?_
  intro N f γ γ' hF
  have hIn : AuxStruct101 F ≤ AuxStruct101 E := by
    rintro _ ⟨c, rfl⟩
    exact ⟨algebraMap F E c, hcomp c⟩
  have hN : AuxNs9.norm_aux P Y m f γ γ' := by
    refine ⟨fun v => ⟨(hF.inf v).1, fun i σ hσ => ?_⟩,
      fun v => ⟨(hF.fin v).1, fun i v' V hv' hV => ?_⟩, hF.unit⟩
    · exact (h_step_45346 E K C' j' h_step_36683 F n P Y σ m h_step_28428 h_step_52333 _
        (AuxNs5753.aux_mem_lem_32 C' j' h_step_36683 _ _ hF.mem) ((hF.inf v).2 i σ hσ)).1 hm
    · obtain ⟨c, hc, u, -, he⟩ := (hF.fin v).2 i v' V hv' hV
      exact ⟨c, hc, u, he⟩
  have aux_sym_6589 := hvol E R N f γ γ' hIn h_step_44942 hF.basis.1 hF.basis.2 hN
  have hEF : (finrank ℚ E : ℝ) = finrank ℚ F * finrank F E := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ F E).symm
  have h_step_15217 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hc1 : (1 : ℝ) ≤ m * (m - 1) / 2 := by nlinarith
  refine AuxNs5753.aux_sym_226 aux_sym_6589 hEF (Nat.cast_nonneg _) ?_
  refine AuxNs5753.aux_lem_358 hc1 hε hL hD h_step_23571 h_step_47789 (abs_nonneg _) (abs_nonneg _) he1 aux_sym_5187
    h_step_3207.le h_step_3433.le hQ hb (sub_add_cancel _ _).ge h_step_41954.le ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => by ring

theorem log_le_lem_395 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := by
  rw [← Int.cast_abs]
  exact Real.log_intCast_nonneg _

theorem aux_lem_5892 (h : auxDef_7751) (hF : numberFieldDef_165) : numberFieldFinrankIdealDef_7 := by
  intro g d m ε hg hm hε
  obtain ⟨B, h⟩ := h g d hg
  obtain ⟨A, A', h⟩ := h m (ε / 2) hm (half_pos hε)
  refine ⟨A, fun F _ _ C S r hd hgen h_step_52168 hS => ?_⟩
  obtain ⟨V, -, h1, h2⟩ := h F C S r hd hgen h_step_52168 hS
  have e1 : V ≤ aux_sym_327 C 1 := le_csInf (hF F C 1 (hgen ▸ hg) one_pos).1 h1
  have e2 : aux_sym_327 C m ≤ _ := csInf_le (hF F C m (hgen ▸ hg) (by omega)).2 h2
  have h_step_15217 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have aux_sym_7858 := mul_nonneg (show (0 : ℝ) ≤ m * (m - 1) / 2 by nlinarith) (mul_nonneg (half_pos hε).le (log_le_lem_395 F))
  rw [mul_div_cancel₀ _ two_ne_zero] at e2
  linarith

theorem aux_lem_690 (h : auxDef_7751) : numberFieldFinrankIdealDef_29 := by
  intro g d ε hg hε
  obtain ⟨B, h⟩ := h g d hg
  obtain ⟨m₀, hm₀⟩ := exists_nat_ge (B / (ε / 2))
  refine ⟨m₀ + 2, fun m hm => ?_⟩
  obtain ⟨A, A', h⟩ := h m (ε / 4) (by omega) (by positivity)
  refine ⟨A + A', fun F E _ _ _ _ _ C C' p S r hd hgen hp h_step_52168 hS n t s γ γ' a1 a2 a3 aux_sym_6438 aux_sym_6135 aux_sym_1912 => ?_⟩
  obtain ⟨V, h1, -, h2⟩ := h F C S r hd hgen h_step_52168 hS
  refine (h2 E C' p hp n t s γ γ' a1 a2 a3 aux_sym_6438 aux_sym_6135 aux_sym_1912).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  have g2 : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have aux_sym_1112 : (m₀ + 2 : ℝ) ≤ m := by exact_mod_cast hm
  have m0 : (0 : ℝ) ≤ m₀ := m₀.cast_nonneg
  have hD := log_le_lem_395 F
  have hL : 0 ≤ ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) := Finset.sum_nonneg fun l _ => Real.log_natCast_nonneg _
  have hR : 0 ≤ ∑ l ∈ S, r l * Real.log (Ideal.absNorm l.asIdeal) := Finset.sum_nonneg fun l hl => mul_nonneg
    ((hS l hl).elim (fun h => by linarith) fun ⟨s, h, h'⟩ => (aux_le_lem_6779 hg (aux_le_lem_3471 h)).trans h')
    (Real.log_natCast_nonneg _)
  simp only [add_mul _ _ (Real.log (Ideal.absNorm _)), Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [div_le_iff₀ (half_pos hε)] at hm₀
  have aux_sym_8407 : B ≤ m ^ 2 / 2 * (ε / 2) := hm₀.trans (mul_le_mul_of_nonneg_right (by nlinarith) (half_pos hε).le)
  have aux_sym_6691 := mul_le_mul_of_nonneg_right aux_sym_8407 (add_nonneg hL hD)
  have aux_sym_5404 := mul_nonneg (show (0 : ℝ) ≤ m / 2 by positivity) (add_nonneg (add_nonneg hR (mul_nonneg (half_pos hε).le hL))
    (mul_nonneg (show (0 : ℝ) ≤ 2 * g - 2 + ε / 4 by linarith) hD))
  have aux_sym_9087 := mul_nonneg (sq_nonneg (m : ℝ)) (mul_nonneg hε.le hD)
  linarith

theorem aux_lem_10521 (h : numberFieldFinrankIdealDef_29) : numberFieldFinrankFinsetDef_23 := fun g d ε hg hε => (h g d ε hg hε).imp fun _ h m hm =>
  (h m hm).imp fun _ h F E _ _ _ _ _ C C' p S r hd hgen hp h_step_52168 hS => h F E C C' p S (fun l => r l) hd hgen hp h_step_52168
    fun l hl => (hS l hl).imp (fun h => by
      have : (2 * g : ℝ) ≤ r l + 2 := by exact_mod_cast (by omega : 2 * g ≤ r l + 2)
      linarith) fun ⟨ν, h, h'⟩ => ⟨ν, aux_lem_21781 h, (aux_sym_5563 hg _).trans (by exact_mod_cast h')⟩

end aux_sym_5167.AuxNs6225.aux_sym_3661

module
public import Proofs.NumberField.NumberFieldFinrankLog35

@[expose] public section

noncomputable section

namespace AuxNs3019.AuxNs1893

open NumberField IsDedekindDomain Module aux_sym_4157 aux_sym_5167.V.aux_sym_7037 MvPolynomial AuxNs3904

variable {F : Type} [Field F] [NumberField F]

private lemma aux_ne_lem_177 {x : F} (hx : x ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F x ≠ 1}.Finite := by
  refine ((HeightOneSpectrum.Support.finite (𝓞 F) x).union
    (HeightOneSpectrum.Support.finite (𝓞 F) x⁻¹)).subset fun v aux_sym_6589 => ?_
  rcases (show v.valuation F x ≠ 1 from aux_sym_6589).lt_or_gt with h | h
  · exact Or.inr (((v.valuation F).one_lt_val_iff (inv_ne_zero hx)).2 (by rwa [inv_inv]))
  · exact Or.inl h

private lemma sum_le_lem_84 {α : Type*} {P Q R : α → Prop} {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hQ : {x | Q x}.Finite) (hR : {x | R x}.Finite)
    (h : ∀ x, P x → Q x ∨ R x) :
    ∑ᶠ (x) (_ : P x), f x ≤ ∑ᶠ (x) (_ : Q x), f x + ∑ᶠ (x) (_ : R x), f x := by
  classical
  have hP : {x | P x}.Finite := (hQ.union hR).subset h
  change ∑ᶠ x ∈ {x | P x}, f x ≤ ∑ᶠ x ∈ {x | Q x}, f x + ∑ᶠ x ∈ {x | R x}, f x
  rw [finsum_mem_eq_finite_toFinset_sum f hP, finsum_mem_eq_finite_toFinset_sum f hQ,
    finsum_mem_eq_finite_toFinset_sum f hR, ← Finset.sum_union_inter]
  refine (Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun x _ _ => hf x).trans
    (le_add_of_nonneg_right (Finset.sum_nonneg fun x _ => hf x))
  simpa using h x (by simpa using hx)

private lemma aux_lem_5916 {N : ℕ} {e : Fin N → F} (he : AuxNs1254.auxDef_10889 e) :
    {v : HeightOneSpectrum (𝓞 F) | ¬ AuxNs1254.AuxNs2605 e v}.Finite := by
  refine ((Set.finite_iUnion fun a => aux_ne_lem_177 (he.2 a)).union
    (Set.finite_iUnion fun a => (Set.toFinite {b | a ≠ b}).biUnion fun b hb =>
      aux_ne_lem_177 (sub_ne_zero.2 (he.1.ne hb)))).subset fun v aux_sym_6589 => ?_
  simp only [Set.mem_ofPred_eq, AuxNs1254.AuxNs2605, not_forall, not_and_or] at aux_sym_6589
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  grind

private lemma lt_of_finset_lem_12 {p q : Finset F} {z w : F} (hz : z ∉ p) (hw : w ∉ q) :
    {v : HeightOneSpectrum (𝓞 F) | 1 < v.valuation F z ∨ 1 < v.valuation F w ∨
      (∃ a ∈ p, v.valuation F (z - a) < 1) ∨ ∃ b ∈ q, v.valuation F (w - b) < 1}.Finite := by
  refine (((HeightOneSpectrum.Support.finite (𝓞 F) z).union
    (HeightOneSpectrum.Support.finite (𝓞 F) w)).union
    ((p.finite_toSet.biUnion fun a ha => aux_ne_lem_177 (F := F) (x := z - a)
      (sub_ne_zero.2 fun h => hz (h ▸ ha))).union
    (q.finite_toSet.biUnion fun b hb => aux_ne_lem_177 (F := F) (x := w - b)
      (sub_ne_zero.2 fun h => hw (h ▸ hb))))).subset ?_
  rintro v (h | h | ⟨a, ha, h⟩ | ⟨b, hb, h⟩)
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact Or.inr (Or.inl (Set.mem_biUnion ha h.ne))
  · exact Or.inr (Or.inr (Set.mem_biUnion hb h.ne))

private lemma le_of_finset_lem_32 {N : ℕ} {p q : Finset F} {e : Fin N → F} (he : AuxNs1254.auxDef_10889 e)
    {S : Fin 2 → Finset (Fin N)} (h_step_11691 : ∀ a ∈ S 0, e a ∈ p) (hS₁ : ∀ a ∈ S 1, e a ∈ q)
    {z w : F} (hz : z ∉ p) (hw : w ∉ q) :
    WeierstrassNumberFieldNs.numberFieldFinrankIdealDef_32 S e ![z, w] ≤ aux_decl_781 p q z w + AuxNs1254.finrankIdealLogDef_10 e := by
  rw [WeierstrassNumberFieldNs.numberFieldFinrankIdealDef_32, aux_decl_781, AuxNs1254.finrankIdealLogDef_10, ← add_div]
  refine div_le_div_of_nonneg_right (sum_le_lem_84 (fun v => Real.log_natCast_nonneg _)
    (lt_of_finset_lem_12 hz hw) (aux_lem_5916 he) ?_) (Nat.cast_nonneg _)
  rintro v (⟨a, h⟩ | ⟨i, h⟩ | ⟨a, b, hab, h⟩ | ⟨i, a, ha, h⟩)
  · exact Or.inr fun hg => h (hg a).1
  · fin_cases i
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (Or.inl h))
  · exact Or.inr fun hg => h.ne ((hg a).2 b hab)
  · fin_cases i
    · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨e a, h_step_11691 a ha, h⟩)))
    · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨e a, hS₁ a ha, h⟩)))

private lemma poly_aeval_eq_lem_33 {σ R K : Type} [Unique σ] [CommRing R] [CommRing K]
    [Algebra R K] (t : σ → K) (f : Polynomial R) :
    aeval t ((uniqueAlgEquiv R σ).symm f) = Polynomial.aeval (t default) f := by
  rw [show (uniqueAlgEquiv R σ).symm f = f.toMvPolynomial default from rfl, aeval_toMvPolynomial]

private lemma of_poly_lem_193 {σ : Type} [Unique σ] {B : ℕ} {f : Polynomial ℤ}
    (hf : AuxNs4962 B f) : aux_sym_388 (2 * B) ((uniqueAlgEquiv ℤ σ).symm f) := by
  have hcoeff : ∀ d, ((uniqueAlgEquiv ℤ σ).symm f).coeff d = f.coeff (d default) :=
    coeff_uniqueAlgEquiv_symm ℤ f
  have habs : ∀ n, (f.coeff n).natAbs ≤ B := fun n => by
    have h := hf.2 n
    rw [← Int.natCast_natAbs] at h
    exact_mod_cast h
  constructor
  · refine Finset.sup_le fun d hd => ?_
    rw [Finsupp.unique_single d, Finsupp.sum_single_index rfl]
    have hd' : f.coeff (d default) ≠ 0 := by rwa [← hcoeff, ← MvPolynomial.mem_support_iff]
    exact (Polynomial.le_natDegree_of_ne_zero hd').trans (hf.1.trans (by omega))
  · rw [Finset.sum_nbij' (fun d => d default) (fun n => Finsupp.single default n)
      (g := fun n => (f.coeff n).natAbs) (t := f.support)
      (fun d hd => by rwa [Polynomial.mem_support_iff, ← hcoeff, ← MvPolynomial.mem_support_iff])
      (fun n hn => by rwa [MvPolynomial.mem_support_iff, hcoeff, Finsupp.single_eq_same,
        ← Polynomial.mem_support_iff])
      (fun d _ => (Finsupp.unique_single d).symm) (fun n _ => Finsupp.single_eq_same)
      (fun d _ => by rw [hcoeff])]
    calc ∑ n ∈ f.support, (f.coeff n).natAbs
        ≤ ∑ n ∈ Finset.range (f.natDegree + 1), (f.coeff n).natAbs :=
          Finset.sum_le_sum_of_subset Polynomial.supp_subset_range_natDegree_succ
      _ ≤ (B + 1) * B := by
          refine (Finset.sum_le_card_nsmul _ _ B fun n _ => habs n).trans ?_
          rw [Finset.card_range, smul_eq_mul]
          exact Nat.mul_le_mul_right _ (by have := hf.1; omega)
      _ ≤ 2 ^ B * 2 ^ B := Nat.mul_le_mul Nat.lt_two_pow_self Nat.lt_two_pow_self.le
      _ = 2 ^ (2 * B) := by rw [← pow_add, two_mul]

private lemma sum_le_lem_32 (hT : auxDef_2526) {N : ℕ} (e : Fin N → F) (z w : F) :
    AuxNs1254.finrankDef_6 (AuxNs1254.aux_sym_7399 e ![z, w]) ≤ ∑ a, ht (e a) + ht z + ht w := by
  calc AuxNs1254.finrankDef_6 (AuxNs1254.aux_sym_7399 e ![z, w])
      ≤ (∑ i, Height.logHeight₁ (AuxNs1254.aux_sym_7399 e ![z, w] i)) / finrank ℚ F :=
        div_le_div_of_nonneg_right (hT F _ _) (Nat.cast_nonneg _)
    _ = ∑ i, ht (AuxNs1254.aux_sym_7399 e ![z, w] i) := by rw [Finset.sum_div]; rfl
    _ = ∑ a, ht (e a) + ht z + ht w := by
        rw [Fin.sum_univ_succ]
        simp only [AuxNs1254.aux_sym_7399, Fin.cons_zero, Fin.cons_succ, aux_sym_7452, zero_add]
        rw [Fin.sum_univ_add]
        simp [Fin.sum_univ_two, add_assoc]

theorem aux_lem_20518 : auxDef_9453 := by
  intro G G' hL hT h_step_54407 hMin aux_sym_6448 hIn g F _ _ p q hF hp hq hp0 aux_sym_2439 hpg h_step_21268 hph h_step_19629 z hz w hw
  classical
  have hG := hL.1
  set s := p ∪ q with hs
  let e : Fin s.card → F := fun a => (s.equivFin.symm a : F)
  have h_step_43751 : Function.Injective e := fun a b h => s.equivFin.symm.injective (Subtype.ext h)
  have he_eq : ∀ x (hx : x ∈ s), e (s.equivFin ⟨x, hx⟩) = x := by simp [e]
  have hframe : AuxNs1254.auxDef_10889 e := ⟨h_step_43751, fun a h => by
    have := (s.equivFin.symm a).2
    simp only [e] at h
    rw [h, hs, Finset.mem_union] at this
    exact this.elim hp0 aux_sym_2439⟩
  have h_step_31341 : ∀ a, ht (e a) ≤ g := fun a =>
    (Finset.mem_union.1 (s.equivFin.symm a).2).elim (hph _) (h_step_19629 _)
  have hN : s.card ≤ 2 * g := (Finset.card_union_le p q).trans (by omega)
  let P : Ideal (MvPolynomial (Fin s.card) ℚ) :=
    RingHom.ker (aeval e : MvPolynomial (Fin s.card) ℚ →ₐ[ℚ] F)
  have hP : AuxNs1254.mvpolyIdealDef_20 P := ⟨RingHom.ker_isPrime _,
    fun a => by simp [P, RingHom.mem_ker, hframe.2 a],
    fun a b hab => by simp [P, RingHom.mem_ker, sub_eq_zero, h_step_43751.ne hab]⟩
  have hcard : ∀ t ⊆ s, (Finset.univ.filter fun a => e a ∈ t).card = t.card := by
    intro t ht
    rw [← Finset.card_image_of_injective _ h_step_43751]
    congr 1
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨a, ha, hax⟩ => hax ▸ ha,
      fun hx => ⟨_, (he_eq x (ht hx)).symm ▸ hx, he_eq x (ht hx)⟩⟩
  let S : Fin 2 → Finset (Fin s.card) :=
    ![Finset.univ.filter fun a => e a ∈ p, Finset.univ.filter fun a => e a ∈ q]
  have hS : ∀ i, (S i).Nonempty := by
    rw [Fin.forall_fin_two]
    exact ⟨Finset.card_pos.1 ((hcard p Finset.subset_union_left).symm ▸ hp.card_pos),
      Finset.card_pos.1 ((hcard q Finset.subset_union_right).symm ▸ hq.card_pos)⟩
  set g₁ := 2 * g + 2 + 2 * G g with hg₁
  have hbasis : mvpolyIdealOptionDef_4 g₁ P (Fin.elim0 : Fin 0 → Fin s.card) := by
    refine ⟨fun r hr => ?_, fun a => ?_⟩
    · rw [r.eq_C_of_isEmpty] at hr ⊢
      have h : r.coeff 0 = 0 := by simpa [P, RingHom.mem_ker] using hr
      simp [h]
    obtain ⟨f, c, hc, hfB, hfc⟩ := hMin g F (e a) hF.1 (h_step_31341 a)
    have hf : Polynomial.aeval (e a) f = 0 := by
      rw [← Polynomial.aeval_map_algebraMap ℚ, algebraMap_int_eq, hfc, map_mul,
        minpoly.aeval, mul_zero]
    refine ⟨(uniqueAlgEquiv ℤ _).symm f, fun h0 => ?_, ?_, ?_⟩
    · have h : f = 0 := (uniqueAlgEquiv ℤ _).symm.injective (h0.trans (map_zero _).symm)
      rw [h, Polynomial.map_zero, eq_comm, mul_eq_zero, Polynomial.C_eq_zero] at hfc
      exact hfc.elim hc (minpoly.ne_zero (Algebra.IsIntegral.isIntegral _))
    · have hb := of_poly_lem_193 (σ := Option (Fin 0)) hfB
      exact ⟨hb.1.trans (by omega), hb.2.trans (Nat.pow_le_pow_right (by norm_num) (by omega))⟩
    · rw [RingHom.mem_ker, poly_aeval_eq_lem_33]
      change aeval e (Polynomial.aeval (X a) f) = 0
      have h := Polynomial.aeval_algHom_apply
        ((aeval e : MvPolynomial (Fin s.card) ℚ →ₐ[ℚ] F).restrictScalars ℤ) (X a) f
      rw [AlgHom.coe_restrictScalars', aeval_X, hf] at h
      exact h.symm
  have hx : ∀ i, ∀ a ∈ S i, ![z, w] i ≠ e a := by
    rw [Fin.forall_fin_two]
    refine ⟨fun a ha h => hz ?_, fun a ha h => hw ?_⟩ <;>
      simp only [S, Matrix.cons_val_zero, Matrix.cons_val_one, Finset.mem_filter,
        Finset.mem_univ, true_and] at ha h <;> rwa [h]
  have hg1 : g ≤ G^[1] g := hG.aux_sym_582 1 g
  have h_step_26024 : 2 ≤ G^[1] g := by have := hG.aux_le_lem_2123 g; simp only [Function.iterate_one]; omega
  have h2g : 2 * g ≤ G^[2] g := hG.aux_sym_351 h_step_26024 hg1
  have hg0 : 2 * g + 2 ≤ G^[3] g := hG.aux_sym_266 h2g (hG.up h_step_26024 (by norm_num : 1 ≤ 2))
  have h_step_6614 : 2 * G g ≤ G^[2] g := hG.aux_sym_351 h_step_26024 le_rfl
  have h_step_11291 : g₁ ≤ G^[4] g := hG.aux_sym_266 hg0 (hG.up h_step_6614 (by norm_num : 2 ≤ 3))
  rcases hIn g₁ s.card 2 0 P Fin.elim0 (by omega) hP hbasis S hS F e ![z, w]
    (fun r hr => RingHom.mem_ker.1 hr) hframe hx with hE | key
  · left
    have happ : Fin.append (e ∘ (Fin.elim0 : Fin 0 → Fin s.card)) ![z, w] = ![z, w] := by
      funext i
      fin_cases i <;> rfl
    rw [happ] at hE
    exact aux_lem_7501 hE (hL.le (hG.aux_le_lem_6 h_step_11291) (by norm_num))
  right
  have hg₀ : s.card ≤ 2 * g + 2 := by omega
  have h_step_15319 : ∀ a, ht (e a) ≤ ((2 * g + 2 : ℕ) : ℝ) := fun a =>
    (h_step_31341 a).trans (by exact_mod_cast (by omega : g ≤ 2 * g + 2))
  have h₁ := aux_sym_6448 (2 * g + 2) F s.card e (S 0) hg₀ h_step_15319 h_step_43751.injOn z (hx 0)
  have h₂ := aux_sym_6448 (2 * g + 2) F s.card e (S 1) hg₀ h_step_15319 h_step_43751.injOn w (hx 1)
  have h_step_40890 := le_of_finset_lem_32 hframe (S := S) (by simp [S]) (by simp [S]) hz hw
  have aux_sym_7598 : ∑ a, ht (e a) ≤ 2 * g * g := by
    refine (Finset.sum_le_card_nsmul _ _ _ fun a _ => h_step_31341 a).trans ?_
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hN) (Nat.cast_nonneg _)
  have h_step_42743 : 0 ≤ ∑ a, ht (e a) := Finset.sum_nonneg fun a _ => aux_sym_6339 _
  have hε : 1 / ((g₁ : ℝ) + 1) ≤ 1 / ((g : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : g + 1 ≤ g₁ + 1))
  have hδ₀ : 0 ≤ 1 / ((g₁ : ℝ) + 1) := by positivity
  have hδ₁ : 1 / ((g₁ : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg g₁ : (0 : ℝ) ≤ g₁)]
  have hδ : 1 / ((g₁ : ℝ) + 1) * AuxNs1254.finrankDef_6 (AuxNs1254.aux_sym_7399 e ![z, w]) ≤
      2 * g * g + 1 / ((g : ℝ) + 1) * ht z + 1 / ((g : ℝ) + 1) * ht w := by
    have a₁ := mul_le_mul_of_nonneg_left (sum_le_lem_32 hT e z w) hδ₀
    have a₂ := mul_le_of_le_one_left h_step_42743 hδ₁
    have a₃ := mul_le_mul_of_nonneg_right hε (aux_sym_6339 z)
    have a₄ := mul_le_mul_of_nonneg_right hε (aux_sym_6339 w)
    rw [mul_add, mul_add] at a₁
    linarith
  let Y : Finset F := Finset.univ.image e ∪
    (Finset.univ ×ˢ Finset.univ).image fun aux_sym_1303 : Fin s.card × Fin s.card => e aux_sym_1303.1 - e aux_sym_1303.2
  have hY : ∀ y ∈ Y, ht y ≤ 2 * (g : ℝ) + 1 := by
    intro y hy
    simp only [Y, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
      and_self, true_and, Prod.exists] at hy
    rcases hy with ⟨a, rfl⟩ | ⟨a, b, rfl⟩
    · linarith [h_step_31341 a, (Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
    · linarith [log_le_lem_657 (e a) (e b), h_step_31341 a, h_step_31341 b, Real.log_two_lt_d9]
  obtain ⟨T, h_step_33833, h_step_52567⟩ := h_step_54407 F Y _ hY
  have h_step_43800 : Y.card ≤ 2 * g + 2 * g * (2 * g) := by
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
    · exact Finset.card_image_le.trans (by simpa using hN)
    · exact Finset.card_image_le.trans (by simpa using Nat.mul_le_mul hN hN)
  have h_step_21078 : AuxNs1254.finrankIdealLogDef_10 e ≤ 2 * ((2 * g + 2 * g * (2 * g) : ℕ) : ℝ) * (2 * g + 1) := by
    have hsub : {v | ¬ AuxNs1254.AuxNs2605 e v} ⊆ (T : Set (HeightOneSpectrum (𝓞 F))) := by
      intro v aux_sym_6589
      by_contra h_step_37996
      refine aux_sym_6589 fun a => ⟨h_step_52567 v h_step_37996 _ (Finset.mem_union_left _
        (Finset.mem_image_of_mem e (Finset.mem_univ a))) (hframe.2 a), fun b hab => h_step_52567 v h_step_37996 _
          (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(a, b), Finset.mem_univ _, rfl⟩))
          (sub_ne_zero.2 (h_step_43751.ne hab))⟩
    refine le_trans ?_ (h_step_33833.trans ?_)
    · rw [AuxNs1254.finrankIdealLogDef_10, aux_decl_841]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      change ∑ᶠ v ∈ {v | ¬ AuxNs1254.AuxNs2605 e v}, _ ≤ _
      rw [finsum_mem_eq_finite_toFinset_sum _ (T.finite_toSet.subset hsub)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (by simpa using hsub)
        fun v _ _ => Real.log_natCast_nonneg _
    · have h_step_42446 : (Y.card : ℝ) ≤ ((2 * g + 2 * g * (2 * g) : ℕ) : ℝ) := by exact_mod_cast h_step_43800
      have : (0 : ℝ) ≤ 2 * g + 1 := by positivity
      nlinarith
  have hdisc : (G (g₁ + finrank ℚ F) : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤
      G (g₁ + g) * (1 + g) := by
    have h₀ : 0 ≤ Real.log |(discr F : ℝ)| := by
      rw [← Int.cast_abs]
      exact Real.log_intCast_nonneg _
    have aux_sym_5417 : Real.log |(discr F : ℝ)| ≤ g := by
      refine (Real.log_le_self (abs_nonneg _)).trans ?_
      rw [← Int.cast_abs, Int.abs_eq_natAbs]
      exact_mod_cast hF.2
    exact mul_le_mul (by exact_mod_cast hG.1 (by have := hF.1; omega)) (by linarith)
      (by linarith) (Nat.cast_nonneg _)
  have hgg : 2 * g * g ≤ G^[3] g := hG.aux_sym_351 h2g (hG.up hg1 (by norm_num : 1 ≤ 2))
  have h_step_22365 : 2 * g + 2 * g * (2 * g) ≤ G^[4] g :=
    hG.aux_sym_266 (hG.up h2g (by norm_num : 2 ≤ 3)) (hG.aux_sym_351 h2g h2g)
  have h_step_1448 : 2 * (2 * g + 2 * g * (2 * g)) ≤ G^[5] g :=
    hG.aux_sym_351 (hG.up h_step_26024 (by norm_num : 1 ≤ 4)) h_step_22365
  have h_step_24825 : 2 * g + 1 ≤ G^[3] g :=
    hG.aux_sym_266 h2g (hG.up (le_trans (by norm_num) h_step_26024) (by norm_num : 1 ≤ 2))
  have h_step_2695 : G (g₁ + g) ≤ G^[6] g :=
    hG.aux_le_lem_6 (hG.aux_sym_266 h_step_11291 (hG.up hg1 (by norm_num : 1 ≤ 4)))
  have h_step_44127 : 1 + g ≤ G^[2] g := hG.aux_sym_266 (le_trans (by norm_num) h_step_26024) hg1
  have hK : 2 * (2 * g + 2 * g * (2 * g)) * (2 * g + 1) + 2 * g * g + G (g₁ + g) * (1 + g) +
      2 * G (2 * g + 2) ≤ G' g :=
    hL.le (hG.aux_sym_266 (hG.aux_sym_266 (hG.aux_sym_266
      (hG.aux_sym_351 h_step_1448 (hG.up h_step_24825 (by norm_num : 3 ≤ 5))) (hG.up hgg (by norm_num : 3 ≤ 6)))
      (hG.aux_sym_351 h_step_2695 (hG.up h_step_44127 (by norm_num : 2 ≤ 6))))
      (hG.up (hG.aux_sym_351 (hG.up h_step_26024 (by norm_num : 1 ≤ 4)) (hG.aux_le_lem_6 hg0))
        (by norm_num : 5 ≤ 8))) (by norm_num)
  have hK' : 2 * ((2 * g + 2 * g * (2 * g) : ℕ) : ℝ) * (2 * g + 1) + 2 * g * g +
      G (g₁ + g) * (1 + g) + 2 * G (2 * g + 2) ≤ G' g := by exact_mod_cast hK
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at key
  simp only [S, Matrix.cons_val_zero, Matrix.cons_val_one, hcard p Finset.subset_union_left,
    hcard q Finset.subset_union_right] at h₁ h₂ key
  linarith

end AuxNs3019.AuxNs1893

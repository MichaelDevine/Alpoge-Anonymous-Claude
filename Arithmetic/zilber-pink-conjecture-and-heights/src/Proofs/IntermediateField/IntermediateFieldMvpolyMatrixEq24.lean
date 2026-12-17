import Proofs.NumberField.NumberFieldMvpolyPoly139
import Proofs.Derivation.DerivationKaehlerMvpoly19
import Proofs.MvPolynomial.MvpolyIdealComplexLe2
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly142

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.M.AuxNs2607
open aux_sym_6671 aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157 aux_sym_6671.aux_sym_4702.aux_sym_9577 aux_sym_6671.AuxNs6506 MvPolynomial Set Function aux_sym_4729.K AuxNs924
open Algebra (adjoin subset_adjoin)
open Fintype (card)
open scoped Classical
section
variable {k E κ : Type} [Field k] [CommRing E] [Algebra k E] [Fintype κ] {O : Subring k} {b : ℕ} {z : κ → E}
omit [Fintype κ] in
theorem aux_sym_7063 {P : MvPolynomial κ k} (h : ∀ a, P.coeff a ∈ O) : ∃ Q, map O.subtype Q = P :=
  mem_range_map_iff_coeffs_subset.2 fun _ u => let ⟨a, _, e⟩ := mem_coeffs_iff.1 u; ⟨⟨_, h a⟩, e.symm⟩
theorem aux_sym_1281 (p : MvPolynomial κ k → Prop) : ∃ (ν : Type) (_ : Fintype ν) (g : ν → MvPolynomial κ k), card ν ≤ (b + 1) ^ card κ ∧
    (∀ l, AuxNs30 b (g l) ∧ p (g l)) ∧ Ideal.span {P | AuxNs30 b P ∧ p P} = Ideal.span (range g) := by
  obtain ⟨t, a, e, i⟩ := exists_linearIndependent k {P | AuxNs30 b P ∧ p P}
  have s : range (Subtype.val : t → _) ≤ Submodule.span k (range fun m : aux_sym_5412 κ b => monomial (aux_sym_1403 m) (1 : k)) := by
    rintro _ ⟨P, rfl⟩
    rw [← coeff_eq_of_mvpoly_lem_9 (a P.2).1.1]
    exact Submodule.sum_mem _ fun m _ => by
      simpa [smul_monomial] using Submodule.smul_mem _ (P.1.coeff (aux_sym_1403 m)) (Submodule.subset_span (R := k) (mem_range_self
        (f := fun m : aux_sym_5412 κ b => monomial (aux_sym_1403 m) (1 : k)) m))
  have := i.finite_of_le_span_finite _ _ s
  have := Fintype.ofFinite t
  refine ⟨t, this, _, ((linearIndependent_le_span_aux' _ i _ s).trans (Fintype.card_range_le _)).trans_eq (by simp), fun l => a l.2, ?_⟩
  rw [Subtype.range_coe]
  exact le_antisymm (Ideal.span_le.2 fun P u => Submodule.span_subset_span k _ t (e.ge (Submodule.subset_span u))) (Ideal.span_mono a)
variable (b O) in
structure AuxNs149 : Prop where
  al : ∀ c, aux_sym_1701 b c → c ∈ O
  flt : ∀ (σ μ ν : Type) [Fintype σ] [Fintype ν] (M : μ → ν → MvPolynomial σ O), card σ ≤ b → card ν ≤ b →
    (∀ i l, AuxNs30 b (map O.subtype (M i l))) → ∀ (x : ν → MvPolynomial σ k) (c : μ → MvPolynomial σ O),
      (∀ i, ∑ l, map O.subtype (M i l) * x l = map O.subtype (c i)) → ∃ y : ν → _, ∀ i, ∑ l, M i l * y l = c i
variable {ν : Type} [Fintype ν] {g : ν → MvPolynomial κ O} (o : AuxNs149 O b) (n : card κ ≤ b) (p : ∀ l, AuxNs30 b (map O.subtype (g l)))
  (e : RingHom.ker (aeval z : _ →ₐ[k] E) = Ideal.span (range fun l => map O.subtype (g l)))
include e
omit [Fintype κ] [Fintype ν] in
theorem aux_sym_6713 (l : ν) : aeval z (g l) = 0 := (aeval_eq_of_mvpoly_lem_45 O z _).symm.trans (e.ge (Ideal.subset_span ⟨l, rfl⟩))
include o n p
theorem AuxNs149.aux_decl_255 (c : card ν ≤ b) {q : MvPolynomial κ O} (h : aeval z q = 0) : q ∈ Ideal.span (range g) := by
  obtain ⟨x, u⟩ := Ideal.mem_span_range_iff_exists_fun.1 (e.le ((aeval_eq_of_mvpoly_lem_45 O z q).trans h))
  obtain ⟨y, v⟩ := o.flt κ Unit ν (fun _ => g) n c (fun _ => p) x (fun _ => q) fun _ => by simpa only [mul_comm] using u
  exact Ideal.mem_span_range_iff_exists_fun.2 ⟨y, by simpa only [mul_comm] using v ()⟩
theorem AuxNs149.aux_sym_378 {μ ρ : Type} [Fintype μ] [Fintype ρ] (M : μ → ρ → MvPolynomial κ O) (c : card ρ + card μ * card ν ≤ b) (aux_sym_3389 : 1 ≤ b)
    (q : ∀ i l, AuxNs30 b (map O.subtype (M i l))) {x : ρ → E} (hx : ∀ l, x l ∈ adjoin k (range z))
    (h : ∀ i, ∑ l, aeval z (M i l) * x l ∈ adjoin O (range z)) :
    ∃ y : ρ → E, (∀ l, y l ∈ adjoin O (range z)) ∧ ∀ i, ∑ l, aeval z (M i l) * y l = ∑ l, aeval z (M i l) * x l := by
  choose x' u using fun l => aux_lem_16176.1 (hx l)
  choose c' v using fun i => aux_lem_16176.1 (h i)
  choose w t using fun i => Ideal.mem_span_range_iff_exists_fun.1 (e.le (show map O.subtype (c' i) - ∑ l, map O.subtype (M i l) * x' l ∈ _ by
    simp only [RingHom.mem_ker, map_sub, map_sum, map_mul, aeval_eq_of_mvpoly_lem_45, u, v, sub_self]))
  obtain ⟨y, s⟩ := o.flt κ μ (ρ ⊕ μ × ν) (fun i => Sum.elim (M i) fun j => if i = j.1 then g j.2 else 0) n (by simpa using c)
    (fun i => Sum.rec (q i) fun j => by
      rw [Sum.elim_inr]
      split_ifs
      exacts [p _, by rw [map_zero, ← C_0]; exact mvpoly_lem_295 (aux_sym_738 aux_sym_3389)]) (Sum.elim x' fun j => w j.1 j.2) c' fun i => by
      rw [sub_eq_iff_eq_add'.1 (t i).symm, Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.sum_eq_single i
        (fun j _ d => by simp [d.symm]) (by simp)]
      simp [mul_comm]
  refine ⟨fun l => aeval z (y (.inl l)), fun l => aux_lem_16176.2 ⟨_, rfl⟩, fun i => ?_⟩
  rw [← v, ← s, Fintype.sum_sum_type, map_add, map_sum, map_sum, Finset.sum_eq_zero (s := Finset.univ (α := μ × ν)) fun j _ => by
    rw [Sum.elim_inr, map_mul]
    split_ifs <;> simp only [aux_sym_6713 e, map_zero, zero_mul], add_zero]
  simp only [map_mul, Sum.elim_inl]
end
section
variable {C E κ : Type} [CommRing C] [CommRing E] [Algebra C E] {z : κ → E} {A : Subring E} (h : ∀ f, f ∈ A ↔ f ∈ adjoin C (range z))
def aux_sym_180 : C →+* A := (algebraMap C E).codRestrict A fun c => (h _).2 (Subalgebra.algebraMap_mem _ c)
def aux_sym_5578 (i : κ) : A := ⟨z i, (h _).2 (subset_adjoin ⟨i, rfl⟩)⟩
theorem aux_lem_9391 {σ : Type} (y : σ → A) (q : MvPolynomial σ C) : (eval₂Hom (aux_sym_180 h) y q).1 = aeval (fun i => (y i).1) q :=
  map_eval₂Hom (aux_sym_180 h) y A.subtype q
theorem aux_sym_8264 (q : MvPolynomial κ C) : (eval₂Hom (aux_sym_180 h) (aux_sym_5578 h) q).1 = aeval z q := aux_lem_9391 h _ q
theorem aux_sym_6806 {q : MvPolynomial κ C} : eval₂Hom (aux_sym_180 h) (aux_sym_5578 h) q = 0 ↔ aeval z q = 0 := Subtype.ext_iff.trans (aux_sym_8264 h q ▸ Iff.rfl)
theorem aux_lem_25861 : Surjective (eval₂Hom (aux_sym_180 h) (aux_sym_5578 h)) := fun f => (aux_lem_16176.1 ((h _).1 f.2)).imp fun q u => Subtype.ext ((aux_sym_8264 h q).trans u)
theorem aux_sym_9211 {σ : Type} {S : Subring E} (l : S ≤ A) (α : S →+* C) (u : ∀ c, algebraMap C E (α c) = c) (y : σ → A) :
    eval₂Hom (Subring.inclusion l) y = (eval₂Hom (aux_sym_180 h) y).comp (map α) :=
  ringHom_ext (fun c => by simpa using Subtype.ext (u c).symm) fun i => by simp
end
theorem aux_sym_36 {k E κ ν P : Type} [Field k] [CommRing E] [IsDomain E] [Algebra k E] [Fintype κ] [Fintype ν] [CommRing P] {O : Subring k}
    [ValuationRing O] {b R d : ℕ} {z : κ → E} {g : ν → MvPolynomial κ O} (o : AuxNs149 O b) (n : card κ ≤ b) (r2 : 2 ≤ R) (aux_sym_8370 : aux_sym_9569^[4] R ≤ b)
    (rb' : R ≤ b) (p : ∀ l, AuxNs30 R (map O.subtype (g l)))
    (e : RingHom.ker (aeval z : _ →ₐ[k] E) = Ideal.span (range fun l => map O.subtype (g l))) (c : card ν + d + card κ * card ν ≤ b)
    {A A₀ : Subring E} (cl : ∀ f, f ∈ A ↔ f ∈ adjoin O (range z)) (top : ∀ f, f ∈ A₀ ↔ f ∈ adjoin k (range z)) {I : Fin d → κ}
    (i : AlgebraicIndependent k fun b => z (I b)) {a : A} (h : a ≠ 0) {a₀ : A₀} (aux_sym_10896 : a₀.1 = a.1) {f : P →+* A₀}
    (u₀ : ((algebraMap A₀ (Localization.Away a₀)).comp f).Etale) (aux_sym_2110 : ∀ p, ∃ q, f p = eval₂Hom (aux_sym_180 top) (aux_sym_5578 top ∘ I) q) (L : Type)
    [CommRing L] [Algebra A L] [IsLocalization.Away a L] : ((algebraMap A L).comp (eval₂Hom (aux_sym_180 cl) (aux_sym_5578 cl ∘ I))).Etale := by
  have p' := fun l => aux_sym_2248 (p l) rb'
  let r : ν ⊕ Fin d → _ := Sum.elim g fun b => X (I b)
  have pr : ∀ l, AuxNs30 R (map O.subtype (r l)) := Sum.rec p fun b => (map_X O.subtype (I b)).symm ▸ aux_sym_10128 (by omega) _
  have j₀ : aux_sym_1681 (aux_sym_180 top) (aux_sym_5578 top) (fun l => map O.subtype (r l)) a₀ := of_ideal_ring_hom_lem_11 (I := I) (aux_lem_25861 top)
    ((RingHom.etale_iff_formallyUnramified_and_smooth _).1 u₀).1 (IsLocalization.injective _
      (powers_le_nonZeroDivisors_of_noZeroDivisors fun u => h (Subtype.ext (aux_sym_10896.symm.trans (congrArg Subtype.val u))))) aux_sym_2110
    (fun q u => Ideal.span_mono (range_subset_iff.2 fun l => by
      exact ⟨⟨.inl l, rfl⟩, (aux_sym_6806 top).2 (e.ge (Ideal.subset_span ⟨l, rfl⟩))⟩) (e.le ((aux_sym_6806 top).1 u))) fun b => ⟨.inr b, map_X _ _⟩
  have j₁ : aux_sym_1681 (aux_sym_180 cl) (aux_sym_5578 cl) r a := fun j => by
    obtain ⟨N, x, u⟩ := j₀ j
    have v : ∀ i, ∑ l, aeval z (pderiv i (r l)) * (x l).1 = (a ^ N * (Pi.single j 1 : κ → A) i).1 := fun i => by
      have := congrArg Subtype.val (u i)
      simp only [AddSubmonoidClass.coe_finset_sum, MulMemClass.coe_mul, aux_sym_8264, pderiv_map, aeval_eq_of_mvpoly_lem_45] at this
      refine this.trans ?_
      by_cases t : i = j <;> simp [t, aux_sym_10896]
    obtain ⟨w, aux_sym_3055, aux_sym_2416⟩ := o.aux_sym_378 n p' e (fun i l => pderiv i (r l)) (by simpa using c) (by omega) (fun i l => by
      rw [← pderiv_map]
      exact aux_sym_2248 (aux_sym_4970.aux_lem_17191 (pr l) r2 i) aux_sym_8370) (fun l => (top _).1 (x l).2) fun i => (v i).symm ▸ (cl _).1 (Subtype.prop _)
    refine ⟨N, fun l => ⟨w l, (cl _).2 (aux_sym_3055 l)⟩, fun i => Subtype.ext (.trans ?_ ((aux_sym_2416 i).trans (v i)))⟩
    simp only [AddSubmonoidClass.coe_finset_sum, MulMemClass.coe_mul, aux_sym_8264]
  have nz := powers_le_nonZeroDivisors_of_noZeroDivisors h
  have := IsLocalization.isDomain_of_le_nonZeroDivisors L nz
  have := aux_sym_2804 O d
  have u := j₁.aux_sym_4978 (B := L) (I := I) (aux_lem_25861 cl) (Sum.rec (fun l => .inl ((aux_sym_6806 cl).2 (aux_sym_6713 e l))) fun b => .inr ⟨b, rfl⟩)
  have u' := alg_hom_eval_of_localization_lem (B := L) (I := I) (aux_lem_25861 cl) a ⟨Finset.univ.image g, by
    rw [Finset.coe_image, Finset.coe_univ, image_univ]
    exact le_antisymm (Ideal.span_le.2 (range_subset_iff.2 fun l => (aux_sym_6806 cl).2 (aux_sym_6713 e l))) fun q t => o.aux_decl_255 n p' e (by omega) ((aux_sym_6806 cl).1 t)⟩
  let := ((algebraMap A L).comp (eval₂Hom (aux_sym_180 cl) (aux_sym_5578 cl ∘ I))).toAlgebra
  have : FaithfulSMul (MvPolynomial (Fin d) O) L := (faithfulSMul_iff_algebraMap_injective _ _).2
    ((IsLocalization.injective L nz).comp fun q q' t => map_injective _ O.subtype_injective (i (((aeval_eq_of_mvpoly_lem_45 _ _ q).trans
      ((aux_lem_9391 cl _ q).symm.trans ((congrArg Subtype.val t).trans (aux_lem_9391 cl _ q')))).trans (aeval_eq_of_mvpoly_lem_45 _ _ q').symm)))
  exact @aux_lem_28211 _ _ _ _ _ _ _ _ _ u' u
variable {F : ℕ → ℕ} {b R : ℕ} {T : aux_sym_6157} {m : T.aux_sym_6412} {V : ValuationSubring ℂ} {K : IntermediateField ℚ ℂ}
theorem aux_decl_7 (flt : cardDef F) (o : aux_sym_6058 b) (l : b ≤ F b) : Ab (F b) fun _ V => ∀ L, aux_sym_10787 b ≤ L → AuxNs149 (AuxNs4571 V L) b := fun p hp t V v L u =>
  ⟨fun c h => have := P.aux_sym_2284 (algebraMap aux_sym_4014 ℂ) h
    ⟨(AuxNs366.aux_sym_1298 b _ this).2.2.2.2.2.1 p hp (l.trans_lt t) V v, u (IntermediateField.subset_adjoin _ _ this)⟩,
  fun σ μ ν _ _ M n n' q x c e => by
    have d : ∀ y i, (Matrix.of fun i l => map (AuxNs4571 V L).subtype (M i l)).mulVec y i = ∑ l, map (AuxNs4571 V L).subtype (M i l) * y l :=
      fun _ _ => rfl
    obtain ⟨y, s, w⟩ := flt σ μ ν b (Matrix.of fun i l => map (AuxNs4571 V L).subtype (M i l)) o n n' q p hp t V v L u x fun i a => by
      rw [d, e, coeff_map]
      exact ⟨((c i).coeff a).2.1, ((c i).coeff a).2.2⟩
    choose y' s' using fun j => aux_sym_7063 (O := AuxNs4571 V L) (P := y j) fun a => ⟨(w j a).1, (w j a).2⟩
    exact ⟨y', fun i => map_injective _ (AuxNs4571 V L).subtype_injective (by
      simp only [map_sum, map_mul, s']
      rw [← d, s, d, e])⟩⟩
theorem val : ValuationRing (AuxNs4571 V K) where
  cond' a c := by
    by_cases u : a.1 = 0
    · exact ⟨0, .inr (Subtype.ext (by simp [u]))⟩
    by_cases v : c.1 = 0
    · exact ⟨0, .inl (Subtype.ext (by simp [v]))⟩
    rcases V.mem_or_inv_mem (c.1 / a.1 : aux_sym_4014) with h | h
    · exact ⟨⟨_, h, K.div_mem c.2.2 a.2.2⟩, .inl (Subtype.ext (mul_div_cancel₀ _ u))⟩
    · exact ⟨⟨(c.1 / a.1)⁻¹, h, K.inv_mem (K.div_mem c.2.2 a.2.2)⟩, .inr (Subtype.ext ((congrArg (c.1 * ·) (inv_div _ _)).trans
        (mul_div_cancel₀ _ v)))⟩
theorem top (f : T.R) : f ∈ m.A ⊤ ⊤ ↔ f ∈ adjoin aux_sym_4014 (range m.z) := (aux_sym_9845 _ f).trans ⟨aux_lem_25380, fun u => (aux_lem_16176.1 u).elim fun P e =>
  (aux_sym_7063 (O := AuxNs4571 ⊤ ⊤) (P := P) fun _ => ⟨trivial, trivial⟩).elim fun Q t => aux_lem_16176.2 ⟨Q, by rw [← aeval_eq_of_mvpoly_lem_45, t, e]⟩⟩
def aux_decl_274 (T : aux_sym_6157) (V : ValuationSubring ℂ) (K : IntermediateField ℚ ℂ) : T.aux_sym_2745 V K ≃+* AuxNs4571 V K :=
  ((AuxNs4571 V K).equivMapOfInjective _ (algebraMap aux_sym_4014 T.R).injective).symm
theorem aux_lem_31898 (c : T.aux_sym_2745 V K) : algebraMap aux_sym_4014 T.R (aux_decl_274 T V K c) = c := congrArg Subtype.val ((aux_decl_274 T V K).symm_apply_apply c)
theorem aux_sym_4369 {ν : Type} [Fintype ν] {g : ν → MvPolynomial m.κ (AuxNs4571 V K)} (o : AuxNs149 (AuxNs4571 V K) b) (n : card m.κ ≤ b) (r2 : 2 ≤ R)
    (aux_sym_8370 : aux_sym_9569^[4] R ≤ b) (rb' : R ≤ b) (p : ∀ l, AuxNs30 R (map (AuxNs4571 V K).subtype (g l)))
    (e : RingHom.ker (aeval m.z : _ →ₐ[aux_sym_4014] T.R) = Ideal.span (range fun l => map (AuxNs4571 V K).subtype (g l)))
    (c : card ν + (T.n + 1) + card m.κ * card ν ≤ b) {f : T.R} (hf : f ∈ adjoin aux_sym_4014 (range m.z)) (I) (a : m.A V K) (l : T.aux_sym_2745 V K ≤ m.A V K)
    (y : Fin (T.n + 1) → m.A V K) (aux_sym_10896 : a.1 = f * (m.z (I 0) * m.J I)) (aux_sym_5223 : ∀ b, (y b).1 = m.z (I b)) (L : Type) [CommRing L]
    [Algebra (m.A V K) L] [IsLocalization.Away a L] : ((algebraMap (m.A V K) L).comp (eval₂Hom (Subring.inclusion l) y)).Etale := by
  by_cases h : a = 0
  · have := IsLocalization.subsingleton (M := .powers a) (S := L) ⟨1, (pow_one a).trans h⟩
    exact triv _
  have cl : ∀ f, f ∈ m.A V K ↔ f ∈ adjoin (AuxNs4571 V K) (range m.z) := aux_sym_9845 _
  obtain rfl : y = aux_sym_5578 cl ∘ I := funext fun b => Subtype.ext (aux_sym_5223 b)
  have l₀ : T.aux_sym_2745 ⊤ ⊤ ≤ m.A ⊤ ⊤ := fun _ u => Subring.subset_closure (.inl u)
  obtain ⟨K₀, -, k, -⟩ := aux_sym_8479 (localization_alg_hom_le_lem m I hf)
  obtain ⟨D, d1, d2, -⟩ := aux_sym_7565 m I (right_ne_zero_of_mul fun u => h (Subtype.ext (aux_sym_10896.trans u)))
  have i : AlgebraicIndependent aux_sym_4014 fun b => m.z (I b) := .of_comp (IsScalarTower.toAlgHom aux_sym_4014 T.R T.Ω)
    (aux_lem_17013 D (fun b => (d1 b).aux_sym_256) fun b => (d1 b).aux_sym_192 (alg_hom_eq_zero_of_ring_hom_lem (d1 b)) _ fun j => (d2 b j).trans (by
      simp only [pderiv_X, Pi.single_apply]
      split_ifs <;> simp))
  have := val (V := V) (K := K)
  have u := k ⊤ le_top ⊤ ⊤ rfl ⟨a.1, (top _).2 (aux_lem_25380 ((cl _).1 a.2))⟩ l₀ (aux_sym_5578 top ∘ I) aux_sym_10896 (fun _ => rfl) 
    (Localization.Away (⟨a.1, (top _).2 (aux_lem_25380 ((cl _).1 a.2))⟩ : m.A ⊤ ⊤))
  rw [aux_sym_9211 cl l (aux_decl_274 T V K).toRingHom aux_lem_31898, ← RingHom.comp_assoc]
  exact RingHom.Etale.stableUnderComposition _ _ (.of_bijective (mapEquiv _ (aux_decl_274 T V K)).bijective) (aux_sym_36 o n r2 aux_sym_8370 rb' p e c cl top i h rfl u
    (fun q => ⟨_, DFunLike.congr_fun (aux_sym_9211 top l₀ ((AuxNs4571 ⊤ ⊤).subtype.comp (aux_decl_274 T ⊤ ⊤).toRingHom) aux_lem_31898 _) q⟩) L)
theorem aux_decl_173 (G : AuxStruct114 F) (aux_sym_9531 : auxDef_4192 F) (flt : cardDef F) (h : aux_sym_7035 m R) : Ab (F^[3] R) fun _ V => ∀ K, aux_sym_10787 (F^[2] R) ≤ K →
    (∀ K', K ≤ K' → ∀ c ∈ m.χ, ∀ (a : m.A V K') (l : T.aux_sym_2745 V K' ≤ m.A V K'), a.1 = m.aux_sym_176 c →
      ((algebraMap (m.A V K') (Localization.Away a)).comp (Subring.inclusion l)).Smooth) ∧
    ((∀ I, m.J I ∈ m.A V K) ∧ ∀ c ∈ m.χ, ∃ (N : ℕ) (a : (Fin (T.n + 1) → m.κ) → m.A V K),
      m.aux_sym_176 c ^ N = ∑ I, (a I).1 * (m.z (I 0) * m.J I)) ∧
    ∀ K', K ≤ K' → ∀ c ∈ m.χ, ∀ I (a : m.A V K') (l : T.aux_sym_2745 V K' ≤ m.A V K') (y : Fin (T.n + 1) → m.A V K'),
      a.1 = m.aux_sym_176 c * (m.z (I 0) * m.J I) → (∀ b, (y b).1 = m.z (I b)) →
      ((algebraMap (m.A V K') (Localization.Away a)).comp (eval₂Hom (Subring.inclusion l) y)).Etale := fun p hp t V v => by
  have l1 : ∀ x, A 1 x ≤ F x := fun x => (Function.id_le_iterate_of_id_le (fun n => (lt_ack_right 6 n).le) 8 _).trans (G.le x)
  have aux_sym_7933 : ∀ x, x ≤ F x := fun x => (lt_ack_right 6 x).le.trans (l1 x)
  obtain ⟨⟨o, n, -, n', -⟩, aux_sym_5952⟩ := id h
  have o₁ : aux_sym_6058 (F R) := o.trans (aux_sym_7933 R)
  have r2 : 2 ≤ F R := le_trans (by norm_num) o₁
  replace n := n.trans (aux_sym_7933 R)
  obtain ⟨ν, _, g, c, q, e⟩ := aux_sym_1281 (b := F R) fun P : MvPolynomial m.κ aux_sym_4014 => aeval m.z P = 0
  rw [← (aux_sym_9531 T m R h.1).1] at e
  have : aux_sym_2733 (aux_sym_4813 o₁) (card m.κ) 0 := ⟨n⟩
  have : aux_sym_2733 (aux_sym_4813 o₁) T.n 0 := ⟨n'.trans (aux_sym_7933 R)⟩
  have : aux_sym_2733 (aux_sym_4813 o₁) (card ν) 2 := ⟨c.trans (aux_sym_5 (aux_sym_4813 o₁) _ _)⟩
  have c1 := (aux_le_lem_3231 o₁ (card ν + (T.n + 1) + card m.κ * card ν)).trans (l1 _)
  have c2 := (aux_le_lem_3231 o₁ (card (Fin (T.n + 1) → m.κ) + card Unit * card ν)).trans (l1 _)
  choose J aux_sym_7167 aux_sym_4350 using aux_sym_5952
  have H := fun K (u : aux_sym_10787 (F (F R)) ≤ K) => aux_decl_7 flt (o₁.trans (aux_sym_7933 _)) (aux_sym_7933 _) p hp t V v K u
  choose g' e' using fun K u l => aux_sym_7063 fun a => (H K u).al _ (aux_sym_8505 ((q l).1.2 a) (aux_sym_7933 _))
  choose J' e'' using fun K u I => aux_sym_7063 fun a => (H K u).al _ (aux_sym_8505 ((aux_sym_7167 I).2 a) ((aux_sym_7933 _).trans (aux_sym_7933 _)))
  have E := fun K u c => aux_sym_4369 (H K u) (n.trans (aux_sym_7933 _)) r2 ((aux_le_lem_5047 o₁).trans (l1 _)) (aux_sym_7933 _) (fun l => (e' K u l).symm ▸ (q l).1)
    ((funext (e' K u)).symm ▸ e) c1 (aux_lem_16176.2 ⟨_, aux_eq_lem_481 m c⟩)
  have aux_sym_725 : ∀ K u I, aeval m.z (J' K u I) = m.J I := fun K u I => by rw [← aeval_eq_of_mvpoly_lem_45, e'', aux_sym_4350]
  have g1 : ∀ K, aux_sym_10787 (F (F R)) ≤ K → ∀ I, m.J I ∈ m.A V K := fun K u I => (aux_sym_9845 _ _).2 (aux_lem_16176.2 ⟨_, aux_sym_725 K u I⟩)
  have g2 : ∀ K, aux_sym_10787 (F (F R)) ≤ K → ∀ c ∈ m.χ, ∃ (N : ℕ) (a : (Fin (T.n + 1) → m.κ) → m.A V K),
      m.aux_sym_176 c ^ N = ∑ I, (a I).1 * (m.z (I 0) * m.J I) := fun K u c w => by
    obtain ⟨N, a, a1, a2⟩ := aux_lem_28347 m (aux_sym_5621 m) (one_mem _) (fun x z => (m.aux_sym_8220 x).elim fun I v => (v.1 (z I)).elim) w
    have s : ∑ I : Fin (T.n + 1) → m.κ, aeval m.z (X (I 0) * J' K u I) * a I = m.aux_sym_176 c ^ N := by simp only [map_mul, aeval_X, aux_sym_725, mul_comm _ (a _), ← a2, mul_one]
    obtain ⟨y, aux_sym_2778, y2⟩ := (H K u).aux_sym_378 (n.trans (aux_sym_7933 _)) (fun l => (e' K u l).symm ▸ aux_sym_2248 (q l).1 (aux_sym_7933 _)) ((funext (e' K u)).symm ▸ e)
      (fun (_ : Unit) (I : Fin (T.n + 1) → m.κ) => X (I 0) * J' K u I) c2 (one_le_two.trans (r2.trans (aux_sym_7933 _))) (fun _ I => by
        rw [map_mul, map_X, e'']
        exact aux_sym_2248 (aux_lem_8308 n (aux_sym_10128 (by omega) _) (aux_sym_2248 (aux_sym_7167 I) (aux_sym_7933 R)) r2) ((aux_le_lem_5047 o₁).trans (l1 _))) a1 fun _ => by
      rw [s]
      exact pow_mem (aux_lem_16176.2 ⟨monomial c 1, by simp [aeval_monomial, aux_sym_6412.aux_sym_176]⟩) N
    exact ⟨N, fun I => ⟨_, (aux_sym_9845 _ _).2 (aux_sym_2778 I)⟩, by simpa only [map_mul, aeval_X, aux_sym_725, mul_comm _ (y _)] using ((y2 ()).trans s).symm⟩
  exact fun K u => ⟨fun K' l c w => aux_lem_163 m (fun I => mul_mem (Subring.subset_closure (.inr ⟨_, rfl⟩)) (g1 K' (u.trans l) I))
    (g2 K' (u.trans l) c w) (E K' (u.trans l) c), ⟨g1 K u, g2 K u⟩, fun K' l c _ I a l' y s s' => E K' (u.trans l) c I a l' y s s' _⟩

end aux_sym_4729.M.AuxNs2607

import Proofs.Valuation.ValuationSubgroupComplex
import Proofs.MvPolynomial.MvpolyMatrixDetEq73
import Proofs.Derivation.DerivationMvpolyIdeal6

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs693
open aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157 aux_sym_6671.AuxNs64 aux_sym_6671.AuxNs64.P aux_sym_6671.aux_sym_3000 MvPowerSeries IsLocalRing
open scoped Classical
variable {T : aux_sym_6157} {m : T.aux_sym_6412} {V : ValuationSubring ℂ} {A : Subgroup T.G} {x y : T.X} {g : T.G} {p : ℕ} {f : T.R} {a b : ℂ}
  {I : aux_sym_6119 m} {τ : aux_sym_2678 T} {σ : Type} {F : MvPowerSeries σ ℂ} {v : T.R →+ ℂ}

theorem aux_sym_240 {A κ L : Type} [CommRing A] [Field κ] [Field L] (r : A →+* κ) (h : ∀ b, ∃ a a', b = r a / r a') (t : A →+* L)
    (z : ∀ a, r a = 0 ↔ t a = 0) : ∃ θ : κ →+* L, ∀ a, θ (r a) = t a := by
  let _ := r.kerLift.toAlgebra
  have := (faithfulSMul_iff_algebraMap_injective _ κ).2 r.kerLift_injective
  have := IsFractionRing.of_field (A ⧸ RingHom.ker r) κ fun b => (h b).elim fun a ⟨a', e⟩ => ⟨Ideal.Quotient.mk _ a, Ideal.Quotient.mk _ a', e⟩
  exact ⟨_, fun a => IsFractionRing.lift_algebraMap (K := κ) (RingHom.lift_injective_of_ker_le_ideal (RingHom.ker r)
    (fun a => (z a).1) fun a => (z a).2) (Ideal.Quotient.mk _ a)⟩
theorem aux_lem_11633 {K : Type} [Field K] [IsAlgClosed K] (O : ValuationSubring K) : IsAlgClosed (ResidueField O) := .of_exists_root _ fun f u i => by
  obtain ⟨g, rfl, d, q⟩ := Polynomial.lifts_and_degree_eq_and_monic (Polynomial.mem_lifts_of_surjective residue_surjective f) u
  obtain ⟨x, e⟩ := IsAlgClosed.exists_aeval_eq_zero K g (d.trans_ne (Polynomial.degree_pos_of_irreducible i).ne')
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (show IsIntegral O x from ⟨g, q, e⟩)
  rw [Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, map_eq_zero_iff _ (IsFractionRing.injective O K)] at e
  exact ⟨_, (Polynomial.eval_map_apply _ y).trans ((congrArg _ e).trans (map_zero _))⟩
variable (V)
abbrev aux_sym_4462 := V.comap (algebraMap aux_sym_4014 ℂ)
abbrev aux_sym_5119 := ResidueField (aux_sym_4462 V)
def aux_sym_6258 : aux_sym_4462 V →+* ℂ := (algebraMap aux_sym_4014 ℂ).comp (aux_sym_4462 V).subtype
def aux_sym_27 (a : ℂ) : aux_sym_5119 V := if h : a ∈ V ∧ a ∈ aux_sym_4014 then residue _ ⟨⟨a, h.2⟩, h.1⟩ else 0
def auxDef_7364 (σ : Type) : Subring (MvPowerSeries σ ℂ) := (map (aux_sym_6258 V)).range
instance : IsAlgClosed (aux_sym_5119 V) := have := IsAlgClosure.isAlgClosed ℚ (K := aux_sym_4014); aux_lem_11633 _
variable {V}
theorem aux_eq_lem_2753 (w : aux_sym_4462 V) : aux_sym_27 V (aux_sym_6258 V w) = residue _ w := dif_pos ⟨w.2, w.1.2⟩
theorem aux_iff_lem_1237 : a ∈ (aux_sym_6258 V).range ↔ a ∈ V ∧ a ∈ aux_sym_4014 := ⟨fun ⟨w, e⟩ => e ▸ ⟨w.2, w.1.2⟩, fun h => ⟨⟨⟨a, h.2⟩, h.1⟩, rfl⟩⟩
theorem aux_lem_21176 (w : aux_sym_4462 V) : residue _ w = 0 ↔ V.valuation (aux_sym_6258 V w) < 1 :=
  (residue_eq_zero_iff w).trans (((aux_sym_4462 V).valuation_lt_one_iff w).trans (by rw [AuxNs462.T.comap_iff_of_ring_hom_lem_10]; rfl))
theorem aux_lem_7964 (h : a ∈ (aux_sym_6258 V).range) : aux_sym_27 V a = 0 ↔ V.valuation a < 1 := by obtain ⟨w, rfl⟩ := h; rw [aux_eq_lem_2753, aux_lem_21176]
theorem aux_sym_4429 (h : a ∈ (aux_sym_6258 V).range) (k : b ∈ (aux_sym_6258 V).range) : aux_sym_27 V a = aux_sym_27 V b ↔ V.valuation (a - b) < 1 := by
  obtain ⟨w, rfl⟩ := h
  obtain ⟨w', rfl⟩ := k
  rw [aux_eq_lem_2753, aux_eq_lem_2753, ← map_sub, ← aux_lem_21176, map_sub, sub_eq_zero]
theorem zmod_exists_of_prime_lem [Fact p.Prime] (l : V.valuation p < 1) : ∃ _ : Algebra (ZMod p) (aux_sym_5119 V), Algebra.IsAlgebraic (ZMod p) (aux_sym_5119 V) := by
  have := (CharP.charP_iff_prime_eq_zero Fact.out).2 ((map_natCast (residue (aux_sym_4462 V)) p).symm.trans ((aux_lem_21176 _).2 (by rwa [map_natCast])))
  let _ := ZMod.algebra (aux_sym_5119 V) p
  refine ⟨_, ⟨fun b => ?_⟩⟩
  obtain ⟨w, rfl⟩ := residue_surjective b
  obtain ⟨f, z, e⟩ := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 (mem_algebraicClosure_iff.1 w.1.2)
  refine ⟨f.primPart.map (algebraMap ℤ _), fun o => (Nat.prime_iff_prime_int.1 (Fact.out : p.Prime)).not_unit (f.isPrimitive_primPart _
    ((Polynomial.C_dvd_iff_dvd_coeff _ _).2 fun i => (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1
      ((Polynomial.coeff_map (algebraMap ℤ (ZMod p)) i).symm.trans (by rw [o]; rfl)))), ?_⟩
  have := IsScalarTower.of_algebraMap_eq' (R := ℤ) (S := ZMod p) (A := aux_sym_5119 V) (RingHom.ext_int _ _)
  rw [Polynomial.aeval_map_algebraMap]
  refine (Polynomial.aeval_algHom_apply (residue (aux_sym_4462 V)).toIntAlgHom w _).trans ((aux_lem_21176 _).2 ?_)
  exact (congrArg _ ((Polynomial.aeval_algHom_apply (aux_sym_6258 V).toIntAlgHom w _).symm.trans
    (Polynomial.aeval_primPart_eq_zero z e))).trans_lt ((map_zero _).trans_lt zero_lt_one)
theorem aux_sym_2058 {R : Type} [CommRing R] (φ : R →+* ℂ) (h : ∀ a, φ a ∈ (aux_sym_6258 V).range) : ∃ t : R →+* aux_sym_5119 V, ∀ a, t a = aux_sym_27 V (φ a) :=
  (aux_sym_111 (aux_sym_6258 V) (Subtype.val_injective.comp Subtype.val_injective) φ).elim fun e q => ⟨(residue _).comp (e.comp ((RingHom.id R).codRestrict _ h)),
    fun a => (aux_eq_lem_2753 _).symm.trans (congrArg _ (q ⟨a, h a⟩))⟩
theorem coeff_iff_lem_2 : F ∈ auxDef_7364 V σ ↔ ∀ μ, coeff μ F ∈ (aux_sym_6258 V).range :=
  ⟨fun ⟨G, e⟩ μ => ⟨coeff μ G, congrArg (coeff μ) e⟩, fun h => ⟨fun μ => (h μ).choose, MvPowerSeries.ext fun μ => (h μ).choose_spec⟩⟩
theorem ring_hom_coeff_eq_lem_2 : ∃ t : auxDef_7364 V σ →+* MvPowerSeries σ (aux_sym_5119 V), ∀ F μ, coeff μ (t F) = aux_sym_27 V (coeff μ F.1) :=
  (aux_sym_111 (map (σ := σ) (aux_sym_6258 V)) (fun _ _ e => MvPowerSeries.ext fun μ => Subtype.ext (Subtype.ext (congrArg (coeff μ) e))) (.id _)).elim
    fun e q => ⟨(map (residue _)).comp e, fun F μ => (aux_eq_lem_2753 _).symm.trans (congrArg (aux_sym_27 V <| coeff μ ·) (q F))⟩
def aux_sym_4713 : auxDef_7364 V σ →+* MvPowerSeries σ (aux_sym_5119 V) := ring_hom_coeff_eq_lem_2.choose
theorem coeff_eq_lem_178 (F : auxDef_7364 V σ) (μ : σ →₀ ℕ) : coeff μ (aux_sym_4713 F) = aux_sym_27 V (coeff μ F.1) := ring_hom_coeff_eq_lem_2.choose_spec F μ
theorem aux_sym_9309 (F : auxDef_7364 V σ) : aux_sym_4713 F = 0 ↔ aux_sym_10453 V F.1 := MvPowerSeries.ext_iff.trans (forall_congr' fun μ => by
  rw [coeff_eq_lem_178, map_zero, aux_lem_7964 (coeff_iff_lem_2.1 F.2 μ)])
theorem aux_sym_9350 (aux_sym_7758 : ringHomComplexCoeffDef_4) (G : AuxStruct77 m V p) (c : auxDef_1495 m V y I τ) (r : m.AuxNs243 aux_sym_4014 y) (h : aux_sym_4592 V (τ f)) : τ f ∈ auxDef_7364 V _ :=
  coeff_iff_lem_2.2 fun μ => aux_iff_lem_1237.2 ⟨h μ, (aux_sym_7758 T m V p G y I τ c).1 r f μ⟩
theorem aux_mem_lem_2237 (r : m.AuxNs243 aux_sym_4014 y) (h : T.ev y f ∈ V) : T.ev y f ∈ (aux_sym_6258 V).range := aux_iff_lem_1237.2 ⟨h, mem_algebraicClosure_iff.2 (aux_sym_6412.aux_lem_29301 r f)⟩
theorem aux_sym_2531 {t : ℂˣ} (u : V.valuation t.1 = 1) (h : m.aux_sym_3628 V y) : m.aux_sym_3628 V (t • y) :=
  ⟨fun i => (show T.ev (t • y) (m.z i) = t.1 ^ 1 * T.ev y (m.z i) from m.aux_sym_7014 i t y).symm ▸
    mul_mem (pow_mem ((V.valuation_le_one_iff _).1 u.le) 1) (h.1 i), h.2.imp fun c q => ⟨q.1, by
    rw [show T.ev (t • y) _ = _ from m.aux_lem_1806 c t y, map_mul, map_pow, u, one_pow, one_mul, q.2]⟩⟩
theorem aux_lem_23811 (h : V.valuation a < 1) (k : b ∈ V) : V.valuation (a * b) < 1 :=
  (map_mul _ _ _).trans_lt ((mul_le_of_le_one_right' ((V.valuation_le_one_iff _).2 k)).trans_lt h)
theorem aux_eq_lem_7260 {s : ℂˣ} {Φ : aux_sym_5908 T} (h : aux_sym_5800 s g Φ) (a : T.G) (f : T.R) : Φ (T.ρ a f) = T.ρ (g⁻¹ * a * g) (Φ f) := aux_eq_lem_11073 fun x => by
  rw [h, aux_eq_lem_303, aux_eq_lem_303, h, T.aux_sym_1126, ← mul_smul, ← mul_smul g, show g * (g⁻¹ * a * g)⁻¹ = a⁻¹ * g by group]
theorem of_ring_hom_lem_29 {κ : Type} [Field κ] {r : m.A V ⊤ →+* κ} {s Φ φ} (h : aux_sym_8188 p s g Φ r r φ) (c : auxDef_1495 m V y I τ) (q : m.aux_sym_3628 V (s • g • y)) :
    aux_sym_5586 Φ r r φ τ := h.reg 1 (one_mem _) 1 (one_mem _) Φ y I τ (by simpa using h.pb) c (by simpa using q)

theorem aux_sym_249 (h : f ∈ T.aux_sym_35 A) (γ : m.Γ) : T.ρ (QuotientGroup.mk γ : m.aux_sym_3717 A).out.1 f = T.ρ γ.1 f := by
  obtain ⟨a, e⟩ := QuotientGroup.mk_out_eq_mul (A.subgroupOf m.Γ) γ
  rw [e, Subgroup.coe_mul, aux_eq_lem_12397, h a.1.1 a.2]
theorem aux_sym_7180 [Fintype (m.aux_sym_3717 A)] (h : f ∈ T.aux_sym_35 A) : ∑ q : m.aux_sym_3717 A, T.ρ q.out.1 f ∈ T.aux_sym_35 m.Γ ∧ ∏ q : m.aux_sym_3717 A, T.ρ q.out.1 f ∈ T.aux_sym_35 m.Γ := by
  have k : ∀ (γ : m.Γ) (q : m.aux_sym_3717 A), T.ρ γ.1 (T.ρ q.out.1 f) = T.ρ (γ • q).out.1 f := fun γ q => by
    rw [← MulAction.Quotient.mk_smul_out, aux_sym_249 h, ← aux_eq_lem_12397]; rfl
  exact ⟨fun γ a => (map_sum _ _ _).trans (Fintype.sum_equiv (MulAction.toPerm (⟨γ, a⟩ : m.Γ)) _ _ (k ⟨γ, a⟩)),
    fun γ a => (map_prod _ _ _).trans (Fintype.prod_equiv (MulAction.toPerm (⟨γ, a⟩ : m.Γ)) _ _ (k ⟨γ, a⟩))⟩
theorem aux_lt_lem_1281 (G : AuxStruct77 m V p) (l : AuxNs34 m A) (e : m.aux_sym_9612 V A) (h : m.aux_sym_3628 V y) (r : m.AuxNs243 aux_sym_4014 y) : ∃ u ∈ m.B V A, V.valuation (T.ev y u) = 1 ∧
    ∀ γ ∈ m.Γ, γ ∉ A → V.valuation (T.ev y (T.ρ γ u)) < 1 := by
  obtain ⟨_, _, _, -, aux_sym_1573⟩ := G.2
  have := m.aux_lem_28116 l.1
  have := Fintype.ofFinite (m.aux_sym_3717 A)
  choose u u1 aux_sym_8753 aux_sym_10939 using fun q : m.aux_sym_3717 A => show ∃ u ∈ m.B V A, V.valuation (T.ev y u) = 1 ∧ (q.out.1 ∉ A → T.ev y (T.ρ q.out.1 u) = 0) from
    (em (q.out.1 ∈ A)).elim (fun a => ⟨1, one_mem _, by simp, absurd a⟩) fun a => by
      have s := h.smul (inv_mem q.out.2)
      obtain ⟨f, b⟩ := not_forall.1 fun c => a (inv_mem_iff.1 (aux_sym_1573.aux_decl_202 G.1 l.1 l.2.1 e (inv_mem q.out.2) (aux_lem_4726 ⟨h, s, c⟩)))
      obtain ⟨b, c⟩ := Classical.not_imp.1 b
      obtain ⟨w, d⟩ := aux_mem_lem_2237 (aux_lem_31831 r _) (aux_sym_6412.aux_mem_lem_769 s.1 b)
      have k : ∀ x, T.ev x (f - algebraMap aux_sym_4014 T.R w.1) = T.ev x f - T.ev (q.out.1⁻¹ • y) f := fun x => by
        rw [map_sub, AlgHom.commutes, ← d]; rfl
      exact ⟨_, sub_mem b (m.aux_le_lem_1756 l.2.1 (m.aux_sym_3826 w.2)), (k y).symm ▸ ((V.valuation_le_one_iff _).2
        (sub_mem (aux_sym_6412.aux_mem_lem_769 h.1 b) (aux_sym_6412.aux_mem_lem_769 s.1 b))).eq_of_not_lt c, fun _ => by rw [aux_eq_lem_303, k, sub_self]⟩
  refine ⟨∏ q, u q, prod_mem fun q _ => u1 q, by simp only [map_prod, aux_sym_8753, Finset.prod_const_one], fun γ a b => ?_⟩
  rw [map_prod, map_prod, Finset.prod_eq_zero (Finset.mem_univ (QuotientGroup.mk ⟨γ, a⟩)) ((congrArg _ (aux_sym_249 (m.aux_sym_7997.1 (u1 _)).1
    ⟨γ, a⟩).symm).trans (aux_sym_10939 _ fun c => b ((A.mul_mem_cancel_left (inv_mem c)).1 
      ((QuotientGroup.eq (s := A.subgroupOf m.Γ) (b := ⟨γ, a⟩)).1 (QuotientGroup.out_eq' _))))), map_zero]
  exact zero_lt_one
theorem aux_sym_7988 (G : AuxStruct77 m V p) (o : A ∈ T.Op) {ι : Type} [Fintype ι] (u : ι → T.R) (h : ∀ i, u i ∈ T.aux_sym_35 A)
    (l : A.relIndex m.Γ < Fintype.card ι) : ∃ c : ι → m.A V ⊤, ∑ i, (c i).1 * u i = 0 ∧ ∃ i, c i ∉ m.aux_sym_251 V ⊤ := by
  obtain ⟨_, _, _, -, aux_sym_1573⟩ := G.2
  have := m.aux_lem_28116 o
  have := Fintype.ofFinite (m.aux_sym_3717 A)
  obtain ⟨c, e, i, z⟩ := Fintype.not_linearIndependent_iff.1 fun q : LinearIndependent T.R fun i (q : m.aux_sym_3717 A) => T.ρ q.out.1 (u i) =>
    l.not_ge (q.fintype_card_le_finrank.trans_eq ((Module.finrank_fintype_fun_eq_card _).trans Nat.card_eq_fintype_card.symm))
  obtain ⟨B, aux_sym_8407, aux_sym_6691⟩ := m.aux_lem_22754 c
  have := m.aux_lem_28116 aux_sym_8407.op
  have := Fintype.ofFinite (m.aux_sym_3717 B)
  obtain ⟨n, q⟩ := Finset.dvd_prod_of_mem (fun q : m.aux_sym_3717 B => T.ρ q.out.1 (c i)) (Finset.mem_univ (QuotientGroup.mk 1))
  have n1 := (aux_sym_7180 (m := m) (aux_sym_6691 i)).2
  have n0 : c i * n ≠ 0 := by
    simpa [aux_sym_249 (aux_sym_6691 i)] using q.symm.trans_ne (Finset.prod_ne_zero_iff.2 fun q _ => (map_ne_zero_iff _ (T.ρ _).injective).2 z)
  rw [q, aux_sym_249 (aux_sym_6691 i), OneMemClass.coe_one, map_one, AlgEquiv.one_apply] at n1
  have aux_sym_6544 : n ∈ T.aux_sym_35 B := fun γ a => mul_left_cancel₀ z (by rw [← n1 γ (aux_sym_8407.le a), map_mul, aux_sym_6691 i γ a])
  choose s t t1 t2 using fun j => aux_sym_1573.aux_decl_22 (aux_sym_7180 (m := m) ((aux_sym_4831 B).mul_mem (aux_sym_6691 j) aux_sym_6544)).1
  have : Nonempty ι := ⟨i⟩
  obtain ⟨j, k⟩ := Finite.exists_max fun j => V.valuation (s j).1
  have s0 : (s j).1 ≠ 0 := fun o => by
    have := t2 i
    rw [show s i = 0 from Subtype.ext (V.valuation.zero_iff.1 (le_zero_iff.1 ((k i).trans_eq (by rw [o, map_zero])))), zero_smul,
      Finset.sum_congr rfl fun q _ => n1 _ q.out.2, Finset.sum_const, nsmul_eq_mul] at this
    exact mul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero) n0 this
  have s1 : s j ≠ 0 := fun o => s0 (congrArg Subtype.val o)
  refine ⟨fun i => ⟨_, m.aux_sym_3826 (c := s i / s j) ((V.valuation_le_one_iff _).1 ((map_div₀ V.valuation (s i).1 (s j).1).trans_le
    (div_le_one_of_le₀ (k i) zero_le')))⟩ * t i, ?_, j, fun o => t1 j (Set.mem_of_eq_of_mem (Subtype.ext (by simp [div_self s1])) o)⟩
  simp only [Subring.coe_mul, ← Algebra.smul_def, div_eq_inv_mul, mul_smul, ← t2, smul_mul_assoc, ← Finset.smul_sum, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_eq_zero fun q _ => ?_, smul_zero]
  have := congrArg (T.ρ q.out.1 <| n * · (QuotientGroup.mk q.out⁻¹)) e
  simp only [Finset.sum_apply, Pi.smul_apply, aux_sym_249 (h _), smul_eq_mul, Finset.mul_sum, map_sum, map_mul, Subgroup.coe_inv, aux_eq_lem_28,
    Pi.zero_apply, mul_zero, map_zero] at this
  exact (Finset.sum_congr rfl fun i _ => by rw [map_mul]; ring).trans this

theorem aux_sym_173 {R : Type} [CommRing R] (i : σ) (F G : MvPowerSeries σ R) : coeff (.single i 1) (F * G) =
    constantCoeff F * coeff (.single i 1) G + constantCoeff G * coeff (.single i 1) F := by
  simpa [← coeff_zero_eq_constantCoeff_apply (pderiv i _), coeff_pderiv, -Derivation.leibniz] using
    congrArg constantCoeff ((pderiv i).leibniz F G)
theorem aux_decl_363 {R : Type} [CommRing R] (i j : σ) (a : R) : coeff (.single i 1) (C a + X j) = if i = j then 1 else 0 := by
  simp [coeff_C, coeff_X, Finsupp.single_left_inj]
variable (y v) in
def aux_sym_6279 : Prop := (∀ f g, v (f * g) = T.ev y f * v g + T.ev y g * v f) ∧ ∀ a, v (algebraMap aux_sym_4014 T.R a) = 0
variable (τ) in
def aux_sym_5955 (ξ : Fin (T.n + 1) → ℂ) : T.R →+ ℂ := .mk' (fun f => ∑ b, ξ b * coeff (.single b 1) (τ f)) fun f g => by
  simp only [map_add, mul_add, Finset.sum_add_distrib]
theorem coeff_sum_eq_of_complex_lem_4 (ξ : Fin (T.n + 1) → ℂ) (f : T.R) : aux_sym_5955 τ ξ f = ∑ b, ξ b * coeff (.single b 1) (τ f) := rfl
theorem eq_of_complex_lem_136 (h : aux_sym_3296 m y I τ) (ξ : Fin (T.n + 1) → ℂ) : aux_sym_6279 y (aux_sym_5955 τ ξ) ∧ ∀ b, aux_sym_5955 τ ξ (m.z (I b)) = ξ b := by
  refine ⟨⟨fun f g => ?_, fun a => (coeff_sum_eq_of_complex_lem_4 ξ _).trans (Finset.sum_eq_zero fun b _ => by
    rw [AlgHom.commutes, alg_hom_complex_eq_lem, coeff_C, if_neg (by simp), mul_zero])⟩, fun b => ?_⟩
  · simp only [coeff_sum_eq_of_complex_lem_4, map_mul, aux_sym_173, h.1, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  · simp only [coeff_sum_eq_of_complex_lem_4, h.2, aux_decl_363]
    simp
theorem aux_sym_6279.comp (h : aux_sym_6279 y v) (Φ : aux_sym_5908 T) (e : ∀ f, T.ev y (Φ f) = T.ev x f) : aux_sym_6279 x (v.comp Φ) :=
  ⟨fun f g => (congrArg v (map_mul Φ f g)).trans (by rw [h.1, e, e]; rfl), fun a => (congrArg v (Φ.commutes a)).trans (h.2 a)⟩
theorem aux_sym_1508 (G : AuxStruct77 m V p) (c : auxDef_1495 m V y I τ) (h : aux_sym_6279 y v) (f : T.R) : v f = ∑ b, v (m.z (I b)) * coeff (.single b 1) (τ f) := by
  obtain ⟨d, e, u⟩ := c.2.1
  obtain ⟨k, k'⟩ := eq_of_complex_lem_136 c.2.2 fun b => v (m.z (I b))
  let _ := Module.compHom ℂ (T.ev y : T.R →+* ℂ)
  obtain ⟨N, q⟩ := (aux_decl_227 T m V p G d e I ℂ).1 (v - aux_sym_5955 τ fun b => v (m.z (I b))) (fun f g => by
    simp only [AddMonoidHom.sub_apply]
    change _ = T.ev y f * _ + T.ev y g * _
    rw [h.1, k.1]; ring) (fun a => sub_eq_zero.2 ((h.2 a).trans (k.2 a).symm)) (fun b => sub_eq_zero.2 (k' b).symm) f
  exact (sub_eq_zero.1 ((mul_eq_zero.1 (show T.ev y (aux_sym_260 m d I ^ N) * (v f - aux_sym_5955 τ _ f) = 0 from q)).resolve_left
    ((map_pow _ _ _).trans_ne (pow_ne_zero N (aux_sym_8036 u).1)))).trans (coeff_sum_eq_of_complex_lem_4 _ f)
theorem aux_sym_4505 (G : AuxStruct77 m V p) (c : auxDef_1495 m V y I τ) (h : aux_sym_6279 y v) (i : aux_sym_4592 V (τ f)) : ((∀ b, v (m.z (I b)) ∈ V) → v f ∈ V) ∧
    ((∀ b, V.valuation (v (m.z (I b))) < 1) → V.valuation (v f) < 1) := by
  rw [aux_sym_1508 G c h f]
  exact ⟨fun q => sum_mem fun b _ => mul_mem (q b) (i _), fun q => V.valuation.map_sum_lt one_ne_zero fun b _ => aux_lem_23811 (q b) (i _)⟩

end aux_sym_6671.AuxNs693

import Proofs.Polynomial.PolySubmoduleIdeal5

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.aux_sym_3000.P
open MvPowerSeries aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157 aux_sym_6671.aux_sym_4702.aux_sym_6157.aux_sym_6412 aux_sym_6671.AuxNs64 aux_sym_6671.AuxNs64.P aux_sym_6671.AuxNs462.T
variable {T : aux_sym_6157} {m : T.aux_sym_6412} {V : ValuationSubring ℂ} {p : ℕ} {A : Subgroup T.G} {x : T.X} {I : aux_sym_6119 m} {τ : aux_sym_2678 T}
variable {s : ℂˣ} {g : T.G} {Φ : aux_sym_5908 T}

theorem aux_lt_lem_614 (G : AuxStruct77 m V p) : V.valuation p < 1 := let ⟨_, _, _, _, _, h⟩ := G; h.aux_sym_4978.1
theorem aux_eq_lem_7260 (b : aux_sym_5800 s g Φ) (γ : T.G) (f : T.R) : T.ρ γ (Φ f) = Φ (T.ρ (g * γ * g⁻¹) f) := aux_eq_lem_11073 fun y => by
  rw [aux_eq_lem_303, b, b, aux_eq_lem_303, T.aux_sym_1126]; simp [mul_smul]
theorem aux_sym_10978 (b : aux_sym_5800 s g Φ) {f : T.R} (h : f ∈ T.aux_sym_35 A) : Φ f ∈ T.aux_sym_35 (aux_sym_4629 g A) := fun γ r => (aux_eq_lem_7260 b γ f).trans (congrArg Φ (h _ r))
theorem aux_lem_25852 (b : aux_sym_5800 s g Φ) {j : ℕ} {f : T.R} (h : T.aux_sym_235 j f) : T.aux_sym_235 j (Φ f) := fun t y => by
  simp only [b _ f, T.aux_sym_1126, smul_smul, mul_comm s t]; simpa only [smul_smul] using h t (s • g • y)
theorem aux_mem_lem_514 (o : A ∈ T.Op) (g : T.G) : aux_sym_4629 g A ∈ T.Op := (T.up _ ((T.up A o).2.2 g⁻¹)).1 _ (by
  rintro _ ⟨a, r, rfl⟩; simpa [mul_assoc] using r)
theorem aux_sym_8240 (x : T.X) (o : A ∈ T.Op) (le : A ≤ m.Γ) (a : g ∈ m.Γ) (h : ∀ f ∈ T.aux_sym_35 A, T.ρ g f = f) : g ∈ A :=
  m.aux_sym_10556 (x := x) o le a fun f r => by rw [← T.aux_sym_2867 g f x, h f r]
theorem aux_decl_264 {H : Subgroup T.G} (le : H ≤ m.Γ) (o : A ∈ T.Op) : ∃ (ι : Type) (_ : Fintype ι) (γ : ι → T.G), (∀ i, γ i ∈ H) ∧
    (∃ i, γ i ∈ A) ∧ ∀ f ∈ T.aux_sym_35 A, (∀ h ∈ H, ∃ i, T.ρ h f = T.ρ (γ i) f) ∧ ∑ i, T.ρ (γ i) f ∈ T.aux_sym_35 H ∧
      ∏ i, T.ρ (γ i) f ∈ T.aux_sym_35 H := by
  haveI : (A.subgroupOf H).FiniteIndex := ⟨mt (Subgroup.relIndex_eq_zero_of_le_right le) (m.op.2 A o)⟩
  haveI := Fintype.ofFinite (H ⧸ A.subgroupOf H)
  refine ⟨H ⧸ A.subgroupOf H, inferInstance, fun q => q.out, fun q => q.out.2, ⟨(1 : H), ?_⟩, fun f r => ?_⟩
  · obtain ⟨t, e⟩ := QuotientGroup.mk_out_eq_mul (A.subgroupOf H) 1
    simp only [e, one_mul]; exact t.2
  have k : ∀ h : H, T.ρ (h : H ⧸ A.subgroupOf H).out f = T.ρ h f := fun h => by
    obtain ⟨t, e⟩ := QuotientGroup.mk_out_eq_mul (A.subgroupOf H) h
    rw [e]; exact (aux_eq_lem_12397 _ _ _).trans (congrArg _ (r _ t.2))
  have k' : ∀ (h : H) (q : H ⧸ A.subgroupOf H), T.ρ h (T.ρ q.out f) = T.ρ (MulAction.toPerm h q).out f := fun h q => by
    rw [MulAction.toPerm_apply, ← MulAction.Quotient.coe_smul_out, k]; exact (aux_eq_lem_12397 _ _ f).symm
  exact ⟨fun h a => ⟨_, (k ⟨h, a⟩).symm⟩, fun h a => (map_sum _ _ _).trans (Fintype.sum_equiv _ _ _ (k' ⟨h, a⟩)),
    fun h a => (map_prod _ _ _).trans (Fintype.prod_equiv _ _ _ (k' ⟨h, a⟩))⟩
theorem aux_sym_9282 : auxDef_1029 := by
  rintro T m V p ⟨-, _, _, _, -, h⟩ w u A o y t
  obtain ⟨B, i, l⟩ := m.aux_sym_5843 o
  obtain ⟨ι, _, a, a1, ⟨i₀, a2⟩, a3⟩ := aux_decl_264 (m := m) le_rfl l.op
  obtain ⟨q, _, e⟩ := u.aux_sym_5619 B
  choose R aux_sym_6736 aux_sym_7689 using fun j => ideal_iff_lem_11 (A := B) (t.smul (inv_mem (a1 j))).1
  obtain ⟨j, -, r⟩ := (Ideal.subset_union_prime (s := Finset.univ) (f := R) i₀ i₀ (fun i _ _ _ => aux_sym_6736 i) (I := q)).1 fun b hb => by
    have n := (e (∏ i, ⟨_, l.aux_sym_472 V (a1 i) b.2⟩)).1 (q.mem_of_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_univ i₀))
      ((Subtype.ext ((m.aux_sym_7997.1 b.2).1 _ a2) : ⟨_, l.aux_sym_472 V (a1 i₀) b.2⟩ = b).symm ▸ hb))
    rw [SubmonoidClass.coe_finset_prod] at n
    by_contra z
    refine (aux_lem_33271 t.1 ((u ⟨_, h.aux_decl_130 (a3 _ (m.aux_sym_7997.1 b.2).1).2.2 (m.aux_sym_7997.1 (prod_mem fun i _ => l.aux_sym_472 V (a1 i) b.2)).2⟩).2.1 n)).ne ?_
    rw [map_prod, map_prod]
    exact Finset.prod_eq_one fun i k => (aux_iff_lem_1376 V (aux_mem_lem_769 t.1 (l.aux_sym_472 V (a1 i) b.2))).2 fun v =>
      z (Set.mem_biUnion k ((aux_sym_7689 i b).2 (aux_eq_lem_303 (a i) y b.1 ▸ v)))
  exact ⟨_, inv_mem (a1 j), t.smul (inv_mem (a1 j)), fun f k b => (aux_sym_7689 j _).1 (r ((e ⟨f, aux_lem_2089 i k⟩).2 b))⟩
def AuxStruct23 (m : T.aux_sym_6412) (E : Set T.R) : Subgroup T.G where
  carrier := {γ | γ ∈ m.Γ ∧ ∀ e ∈ E, T.ρ γ e = e}
  mul_mem' a b := ⟨mul_mem a.1 b.1, fun e r => by rw [aux_eq_lem_12397, b.2 e r, a.2 e r]⟩
  one_mem' := ⟨one_mem _, fun e _ => by simp⟩
  inv_mem' {γ} a := ⟨inv_mem a.1, fun e r => (T.ρ γ).injective (by rw [aux_eq_lem_28, a.2 e r])⟩
theorem aux_eq_lem_11511 (G : AuxStruct77 m V p) (c : auxDef_1495 m V x I τ) :
    V.valuation (T.ev x (m.z (I 0) * m.J I)) = 1 ∧ V.valuation (T.ev x (m.z (I 0))) = 1 := by
  obtain ⟨d, -, u⟩ := c.2.1
  have l := fun a h => (V.valuation_le_one_iff _).2 (m.aux_mem_lem_930 (K := ⊤) c.1.1 a h)
  rw [aux_sym_260, map_mul, map_mul] at u
  have a := eq_one_of_one_le_mul_right (l _ (m.aux_mem_lem_1651 V d)) (l _ (mul_mem (m.aux_mem_lem_1810 V _) (aux_mem_lem_31 G I))) u.ge
  exact ⟨a, eq_one_of_one_le_mul_left (l _ (m.aux_mem_lem_1810 V _)) (l _ (aux_mem_lem_31 G I)) (by rw [← map_mul, ← map_mul, a])⟩
variable (inj : auxDef_3965) (G : AuxStruct77 m V p) (c : auxDef_1495 m V x I τ)
include inj G c
theorem aux_lem_9251 {a : T.R} (h : a ∈ m.A V ⊤) : aux_sym_4592 V (τ a) := ((inj T m V p G x).2 I τ c ⟨a, h⟩).1
theorem aux_sym_6302 {f : T.R} (h : τ f = 0) : f = 0 := by
  obtain ⟨w, u, k⟩ := aux_sym_5084 inj T m V p G x I τ c
  obtain ⟨-, _, _, _, -, aux_sym_1573⟩ := G
  obtain ⟨a, e⟩ := aux_sym_1573.val u (T.ι f)
  obtain rfl | a0 := eq_or_ne a 0
  · exact (map_eq_zero_iff _ aux_injective_lem_259).1 (by simpa using e)
  have z : τ (algebraMap aux_sym_4014 _ a⁻¹ * f) = 0 := by rw [map_mul, h, mul_zero]
  have := (k _ (by rw [z]; exact fun _ => zero_mem _)).2.2 (by rw [z]; exact fun _ => by simp)
  rw [map_mul, map_mul, e, ← map_mul, ← map_mul, ← map_mul, inv_mul_cancel₀ a0, map_one, map_one, map_one] at this
  exact absurd this (lt_irrefl _)
theorem aux_lem_20034 (r : m.AuxNs243 aux_sym_4014 x) {E : Set T.R} (fin : E.Finite) (hE : ∀ e ∈ E, aux_sym_4592 V (τ e)) {f : T.R} (h : f ∈ T.aux_sym_35 (AuxStruct23 m E))
    (i : IsIntegral (m.A V ⊤) f) : aux_sym_4592 V (τ f) := by
  let S := (subringComplexDef_10 V _).comap (τ : T.R →+* AuxNs30 T ℂ)
  have pS : ∀ n : ℕ, (p : T.R) ^ n ∈ S := fun n => pow_mem (natCast_mem S p) n
  have k : ∀ y ∈ Subring.closure (T.ι '' ((T.aux_sym_2745 ⊤ ⊤ : Set T.R) ∪ (.range m.z ∪ E))), ∃ (n : ℕ) (a : T.R), p ^ n * a ∈ S ∧ T.ι a = y :=
    fun y t => Subring.closure_induction (by
      rintro _ ⟨_, ⟨a, -, rfl⟩ | ⟨j, rfl⟩ | t, rfl⟩
      · obtain ⟨n, q⟩ := mem_of_prime_lem_74 V G.1 (aux_lt_lem_614 G) (mem_algebraicClosure_iff.1 a.2)
        exact ⟨n, _, iff_of_complex_lem_122.2 (aux_lem_9251 inj G c (by simpa using m.aux_sym_3826 (c := p ^ n * a) (by simpa using q))), rfl⟩
      · exact ⟨0, _, mul_mem (pS 0) (iff_of_complex_lem_122.2 (aux_lem_9251 inj G c (m.aux_mem_lem_1810 V j))), rfl⟩
      · exact ⟨0, _, mul_mem (pS 0) (iff_of_complex_lem_122.2 (hE _ t)), rfl⟩) ⟨0, 0, by simp, map_zero _⟩ ⟨0, 1, by simp, map_one _⟩ (by
      rintro _ _ - - ⟨n, a, u, rfl⟩ ⟨n', a', u', rfl⟩
      exact ⟨n + n', a + a', by convert add_mem (mul_mem (pS n') u) (mul_mem (pS n) u') using 1; ring, map_add _ _ _⟩) (by
      rintro _ - ⟨n, a, u, rfl⟩
      exact ⟨n, -a, by simpa using u, map_neg _ _⟩) (by
      rintro _ _ - - ⟨n, a, u, rfl⟩ ⟨n', a', u', rfl⟩
      exact ⟨n + n', a * a', by convert mul_mem u u' using 1; ring, map_mul _ _ _⟩) t
  obtain ⟨y, hy, y', hy', e⟩ := Subfield.mem_closure_iff.1 (aux_lem_14916 T m E f fin fun γ a b => h γ ⟨a, b⟩)
  obtain ⟨n, a, u, rfl⟩ := k y hy
  obtain ⟨n', b, u', rfl⟩ := k y' hy'
  obtain rfl | aux_sym_3389 := eq_or_ne b 0
  · rw [map_zero, div_zero] at e
    rw [(map_eq_zero_iff _ aux_injective_lem_259).1 e.symm, map_zero]; exact fun _ => zero_mem _
  obtain rfl : a = f * b := aux_injective_lem_259 (by rw [map_mul, ← e, div_mul_cancel₀ _ ((map_ne_zero_iff _ aux_injective_lem_259).2 aux_sym_3389)])
  obtain ⟨Q, aux_sym_9284, aux_sym_4884, aux_sym_6486⟩ : ∃ Q, Q ≠ 0 ∧ Q ∈ S ∧ Q * f ∈ S := ⟨p ^ n * (p ^ n' * b), by simp [G.1.ne_zero, aux_sym_3389], mul_mem (pS n) u',
    by convert mul_mem (pS n') u using 1; ring⟩
  obtain ⟨P, aux_sym_918, aux_sym_3199⟩ := i
  refine aux_lem_9171 V _ _ (τ (Q ^ P.natDegree)) (fun z => pow_ne_zero _ aux_sym_9284 (aux_sym_6302 inj G c z)) (fun a => ⟨coeff_mem_lem_16 G c r _ a, coeff_mem_lem_16 G c r _ a⟩)
    fun n => iff_of_complex_lem_122.1 ?_
  rw [← map_pow, ← map_mul]
  change _ * _ ∈ S
  rw [← Polynomial.aeval_X_pow (R := m.A V ⊤) (x := f), ← Polynomial.aeval_modByMonic_eq_self_of_root (q := P) aux_sym_3199,
    Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le (Polynomial.natDegree_modByMonic_le _ aux_sym_918)), Finset.mul_sum]
  refine sum_mem fun j t => ?_
  obtain ⟨d, e⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_lt_succ (Finset.mem_range.1 t))
  rw [Algebra.smul_def, mul_left_comm, e, pow_add, mul_assoc, ← mul_pow]
  exact mul_mem (iff_of_complex_lem_122.2 (aux_lem_9251 inj G c (Subtype.property _))) (mul_mem (pow_mem aux_sym_4884 _) (pow_mem aux_sym_6486 _))
omit inj G c
def aux_decl_559 (n : ℕ) : Fin (n + 1) → MvPowerSeries (Fin n) ℂ := Fin.cons 0 MvPowerSeries.X
theorem aux_eq_zero_lem_314 (n : ℕ) : ∀ b, constantCoeff (aux_decl_559 n b) = 0 := Fin.cases (map_zero _) fun _ => constantCoeff_X _
theorem aux_mem_lem_1156 (n : ℕ) : ∀ b, aux_decl_559 n b ∈ (map (aux_sym_2693 V)).range := Fin.cases (zero_mem _) fun b => ⟨.X b, map_X _ _⟩
def aux_sym_6682 {σ σ' : Type} [Finite σ] {a : σ → MvPowerSeries σ' ℂ} (z : ∀ b, constantCoeff (a b) = 0) (τ : T.R →ₐ[aux_sym_4014] MvPowerSeries σ ℂ) :
    T.R →ₐ[aux_sym_4014] MvPowerSeries σ' ℂ := ((substAlgHom (hasSubst_of_constantCoeff_zero z)).restrictScalars aux_sym_4014).comp τ
section
variable {σ σ' : Type} [Finite σ] {a : σ → MvPowerSeries σ' ℂ} (z : ∀ b, constantCoeff (a b) = 0) (τ : T.R →ₐ[aux_sym_4014] MvPowerSeries σ ℂ)
theorem aux_eq_lem_9450 (f : T.R) : aux_sym_6682 z τ f = subst a (τ f) := substAlgHom_apply (hasSubst_of_constantCoeff_zero z) (τ f)
theorem eq_of_complex_lem_287 {f : T.R} {y : ℂ} {F} (h : τ f = C y + F) : aux_sym_6682 z τ f = C y + subst a F := by
  rw [← substAlgHom_apply (hasSubst_of_constantCoeff_zero z)]
  exact (congrArg (substAlgHom (R := ℂ) (hasSubst_of_constantCoeff_zero z)) h).trans ((map_add _ _ _).trans (congrArg (· + _)
    ((substAlgHom (R := ℂ) (hasSubst_of_constantCoeff_zero z)).commutes y)))
theorem aux_eq_lem_1374 (f : T.R) : constantCoeff (aux_sym_6682 z τ f) = constantCoeff (τ f) := by
  rw [eq_of_complex_lem_287 z τ (add_sub_cancel (C (constantCoeff (τ f))) _).symm, map_add, constantCoeff_C,
    constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero z) z (by simp), add_zero]
theorem eq_of_complex_lem_379 {f : T.R} {y : ℂ} {b} (h : τ f = C y + .X b) : aux_sym_6682 z τ f = C y + a b := by
  rw [eq_of_complex_lem_287 z τ h, subst_X (hasSubst_of_constantCoeff_zero z)]
end
abbrev aux_sym_120 (τ : aux_sym_2678 T) := aux_sym_6682 (aux_eq_zero_lem_314 T.n) τ
theorem aux_lem_22311 (t : aux_sym_3296 m x I τ) : T.aux_decl_553 x (m.z (I 0)) (fun b => m.z (I b.succ)) (aux_sym_120 τ) :=
  ⟨fun f => (aux_eq_lem_1374 _ _ f).trans (t.1 f), (eq_of_complex_lem_379 _ _ (t.2 0)).trans (add_zero _), fun b => eq_of_complex_lem_379 _ _ (t.2 b.succ)⟩
theorem aux_mem_lem_2175 (G : AuxStruct77 m V p) (c : auxDef_1495 m V x I τ) (r : m.AuxNs243 aux_sym_4014 x) {f : T.R} (h : aux_sym_4592 V (τ f)) : aux_sym_120 τ f ∈ (map (aux_sym_2693 V)).range :=
  aux_eq_lem_9450 _ τ f ▸ mem_of_complex_lem_46 aux_injective_lem_302 (aux_eq_zero_lem_314 _) (aux_mem_lem_1156 _) (aux_lem_8092.2 ⟨h, coeff_mem_lem_16 G c r f⟩)
theorem coeff_mem_lem_15 (G : AuxStruct77 m V p) (c : auxDef_1495 m V x I τ) (r : m.AuxNs243 aux_sym_4014 x) (f : T.R) (a) : coeff a (aux_sym_120 τ f) ∈ aux_sym_4014 := by
  have k : ∀ {σ : Type} {F : MvPowerSeries σ ℂ}, F ∈ (map (algebraMap aux_sym_4014 ℂ)).range ↔ ∀ a, coeff a F ∈ aux_sym_4014 :=
    aux_lem_22892.trans (forall_congr' fun _ => ⟨fun ⟨y, e⟩ => e ▸ y.2, fun h => ⟨⟨_, h⟩, rfl⟩⟩)
  exact k.1 (aux_eq_lem_9450 _ τ f ▸ mem_of_complex_lem_46 Subtype.val_injective (aux_eq_zero_lem_314 _) (fun b => k.2 (aux_lem_8092.1 (aux_mem_lem_1156 (V := V) _ b)).2)
    (k.2 (coeff_mem_lem_16 G c r f))) a
theorem aux_lem_20167 (pu : primeCoeffDef_6) (G : AuxStruct77 m V p) (c : auxDef_1495 m V x I τ) (r : m.AuxNs243 aux_sym_4014 x) (l : AuxNs34 m A) (h : ∀ f ∈ m.B V A, aux_sym_4592 V (aux_sym_120 τ f)) :
    m.aux_sym_9612 V A := let ⟨hp, K, π, s, d, aux_sym_1573⟩ := G
  pu T m V K π s p hp d aux_sym_1573 A l.1 l.2.1 l.2.2 (.inr ⟨x, I, aux_sym_120 τ, c.1, r, (aux_eq_lem_11511 ⟨hp, K, π, s, d, aux_sym_1573⟩ c).1, aux_lem_22311 c.2.2, h⟩)
theorem aux_lem_32520 (pu : primeCoeffDef_6) (inj : auxDef_3965) : finsetDef_129 := by
  intro T m V p G x I τ c r E h
  obtain ⟨A, l, k⟩ := m.aux_lem_22754 fun e : E => e.1
  obtain ⟨ι, _, γ, -, -, q⟩ := aux_decl_264 (m := m) le_rfl l.op
  let E' := {y | ∃ f ∈ E, ∃ g ∈ m.Γ, y = T.ρ g f}
  have L : AuxNs34 m (AuxStruct23 m E') := ⟨(T.up A l.op).1 _ fun a t => ⟨l.le t, by
      rintro _ ⟨f, u, g, v, rfl⟩; exact (m.aux_sym_7997.1 (l.aux_sym_472 ⊤ v (aux_sym_5613 (k ⟨f, u⟩)))).1 a t⟩, fun _ a => a.1, ⟨fun a t b => ⟨(b * a * b⁻¹).2, by
      rintro _ ⟨f, u, g, v, rfl⟩
      change T.ρ (b.1 * a.1 * b.1⁻¹) _ = _
      rw [aux_eq_lem_12397, aux_eq_lem_12397, show T.ρ a.1 (T.ρ b.1⁻¹ (T.ρ g f)) = _ from t.2 _ ⟨f, u, _, mul_mem (inv_mem b.2) v, (aux_eq_lem_12397 _ _ _).symm⟩, aux_eq_lem_28]⟩⟩⟩
  refine ⟨_, L, aux_lem_20167 pu G c r L fun f t => (aux_lem_8092.1 (aux_mem_lem_2175 G c r (aux_lem_20034 inj G c r ((Set.finite_range fun i : ι × E =>
    T.ρ (γ i.1) i.2.1).subset ?_) ?_ (m.aux_sym_7997.1 t).1 (m.aux_sym_7997.1 t).2))).1, fun f u a t => t.2 f ⟨f, u, 1, one_mem _, by simp⟩⟩ <;>
    rintro _ ⟨f, u, g, v, rfl⟩
  exacts [let ⟨i, e⟩ := (q f (k ⟨f, u⟩)).1 g v; ⟨(i, ⟨f, u⟩), e.symm⟩, h f u g v]
theorem aux_decl_441 (G : AuxStruct77 m V p) (c : auxDef_1495 m V x I τ) (r : m.AuxNs243 aux_sym_4014 x) (fx : ∀ f, T.ev x (Φ f) = T.ev x f) (h : ∀ i, aux_sym_4592 V (τ (Φ (m.z i)))) :
    ∃ (φ : Fin T.n → MvPowerSeries (Fin T.n) ℂ) (u u' : MvPowerSeries (Fin T.n) ℂ), (∀ b, constantCoeff (φ b) = 0 ∧ φ b ∈ (map (aux_sym_2693 V)).range) ∧
      u ∈ (map (aux_sym_2693 V)).range ∧ u' ∈ (map (aux_sym_2693 V)).range ∧ u * u' = 1 ∧ constantCoeff u = 1 ∧
      (∀ j f, T.aux_sym_235 j f → aux_sym_120 τ (Φ f) * u ^ j = subst φ (aux_sym_120 τ f)) ∧ aux_sym_120 τ (Φ (m.z (I 0))) * u = C (T.ev x (m.z (I 0))) ∧
      ∀ b, aux_sym_120 τ (Φ (m.z (I b.succ))) * u = C (T.ev x (m.z (I b.succ))) + φ b := by
  obtain ⟨t1, t2, aux_sym_9222⟩ := aux_lem_22311 c.2.2
  have h_step_42461 : ∀ i, (C (T.ev x (m.z i)) : MvPowerSeries (Fin T.n) ℂ) ∈ (map (aux_sym_2693 V)).range := fun i => ⟨C ⟨⟨_, r i⟩, c.1.1 i⟩, map_C _ _⟩
  obtain ⟨h', a1, a2⟩ := aux_eq_lem_6123 (aux_mem_lem_2175 G c r (h (I 0))) (by rw [t1, fx, (aux_eq_lem_11511 G c).2])
  obtain ⟨u, aux_sym_538⟩ : ∃ u, u = C (T.ev x (m.z (I 0))) * h' := ⟨_, rfl⟩
  have aux_sym_8300 : u ∈ (map (aux_sym_2693 V)).range := aux_sym_538 ▸ mul_mem (h_step_42461 _) a1
  have u1 : constantCoeff u = 1 := by rw [aux_sym_538, map_mul, constantCoeff_C, ← fx, ← t1, ← map_mul, a2, map_one]
  obtain ⟨u', aux_sym_8407, aux_sym_6691⟩ := aux_eq_lem_6123 aux_sym_8300 (by rw [u1, map_one])
  let σ := (Polynomial.eval₂AlgHom ((aux_sym_120 τ).comp (Φ : T.R →ₐ[aux_sym_4014] T.R)) u fun _ => Commute.all _ _).comp T.aux_sym_9676
  have s1 : ∀ j f, T.aux_sym_235 j f → σ f = aux_sym_120 τ (Φ f) * u ^ j := fun j f d =>
    (congrArg (Polynomial.eval₂ _ u) (aux_eq_lem_15515 d)).trans (Polynomial.eval₂_monomial _ _)
  have s2 : ∀ f, constantCoeff (σ f) = T.ev x f := fun f => by
    rw [aux_sym_4924 f, map_sum, map_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [s1 j _ (coeff_lem_24 f j), map_mul, map_pow, u1, one_pow, mul_one, t1, fx]
  have z : ∀ b : Fin T.n, constantCoeff (σ (m.z (I b.succ)) - C (T.ev x (m.z (I b.succ)))) = 0 := fun b => by simp [s2]
  have e0 : aux_sym_120 τ (Φ (m.z (I 0))) * u = C (T.ev x (m.z (I 0))) := by rw [aux_sym_538, mul_left_comm, a2, mul_one]
  obtain ⟨d, k, n⟩ := aux_ne_zero_lem_220 c
  refine ⟨_, u, u', fun b => ⟨z b, sub_mem (s1 1 _ (m.aux_sym_7014 _) ▸ mul_mem (aux_mem_lem_2175 G c r (h _)) (pow_mem aux_sym_8300 1)) (h_step_42461 _)⟩, aux_sym_8300, aux_sym_8407, aux_sym_6691, u1,
    fun j f t => (s1 j f t).symm.trans ((aux_sym_6015 G k n σ (aux_sym_6682 z (aux_sym_120 τ)) s2 (fun f => (aux_eq_lem_1374 _ _ f).trans (t1 f)) (Fin.cases ?_ fun b => ?_) f).trans
      (aux_eq_lem_9450 _ _ f)), e0, fun b => by rw [add_sub_cancel, s1 1 _ (m.aux_sym_7014 _), pow_one]⟩
  · rw [s1 1 _ (m.aux_sym_7014 _), pow_one, e0, eq_of_complex_lem_287 z _ (t2.trans (add_zero _).symm), ← substAlgHom_apply (hasSubst_of_constantCoeff_zero z),
      map_zero, add_zero]
  · rw [eq_of_complex_lem_379 z _ (aux_sym_9222 b), add_sub_cancel]

end aux_sym_6671.aux_sym_3000.P

import Proofs.IntermediateField.IntermediateFieldMvpolyPoly169
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyInjective4

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_3000.aux_sym_3159
open Matrix MvPowerSeries aux_sym_6671.aux_sym_4702 aux_sym_6671.AuxNs64
open aux_sym_6671.aux_sym_4702.aux_sym_6157 hiding X ext
open AuxNs6498 (aux_sym_360 aux_sym_10430 Eqv finrankDef_2 aux_sym_6058 aux_sym_3395 aux_decl_38 aux_sym_79 auxDef_501 auxDef_8790 AuxStruct76 aux_sym_5701 aux_sym_3254 AuxNs235 auxDef_9)

section
variable {P : ℕ → ValuationSubring ℂ → Prop} {R R' : ∀ p, aux_sym_360 p → Prop} {N : ℕ}
theorem aux_lem_13102 (h : aux_sym_3372 P) : aux_sym_298 fun p v => P p v.V := ⟨⊥, inferInstance, h.imp fun _ a => ⟨a.1, fun p b c V l _ _ => a.2 p b c V l⟩⟩
theorem aux_lem_27277 (h : aux_sym_1633 R) : aux_sym_298 R := ⟨⊥, inferInstance, h.imp fun _ a => ⟨a.1, fun p b c V l l' _ => a.2 p b c V l l'⟩⟩
theorem of_prime_lem_42 (h : aux_sym_298 R) (k : ∀ p v, p.Prime → R p v → R' p v) : aux_sym_298 R' :=
  h.imp fun _ a => ⟨a.1, a.2.imp fun _ b => ⟨b.1, fun p c d V l l' s => k p _ c (b.2 p c d V l l' s)⟩⟩
theorem aux_lem_25320 {ι : Type} [Finite ι] {R : ι → ∀ p, aux_sym_360 p → Prop} (h : ∀ i, aux_sym_298 (R i)) : aux_sym_298 fun p v => ∀ i, R i p v := by
  choose K f N a b using h
  have := Fintype.ofFinite ι
  exact ⟨⨆ i, K i, inferInstance, ∏ i, N i, Finset.prod_pos fun i _ => a i, fun p c d V l l' s i =>
    b i p c (mt (·.trans (Finset.dvd_prod_of_mem N (Finset.mem_univ i))) d) V l l' fun x t => s x (le_iSup K i t)⟩
theorem aux_lem_18178 (h : aux_sym_298 R) (k : aux_sym_298 R') : aux_sym_298 fun p v => R p v ∧ R' p v :=
  of_prime_lem_42 (aux_lem_25320 (R := fun b : Bool => cond b R R') (Bool.rec k h)) fun _ _ _ a => ⟨a true, a false⟩
theorem aux_lem_3875 (h : 0 < N) : aux_sym_298 fun p _ => ¬ p ∣ N := ⟨⊥, inferInstance, N, h, fun _ _ b _ _ _ _ => b⟩
theorem mem_of_complex_lem_72 {c : ℂ} (h : c ∈ aux_sym_4014) : aux_sym_298 fun _ v => c ∈ v.V := by
  obtain ⟨d, d0, i⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 (mem_algebraicClosure_iff.1 h)).exists_integral_multiple
  refine of_prime_lem_42 (aux_lem_3875 (Int.natAbs_pos.2 d0)) fun p v hp n => by_contra fun k => ?_
  obtain ⟨a, b, e⟩ := (Nat.prime_iff_prime_int.1 hp).irreducible.coprime_iff_not_dvd.2 (mt Int.natCast_dvd.1 n)
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := v.V) (i.smul b).tower_top
  have l := not_le.1 (mt (v.V.valuation_le_one_iff c).1 k)
  have e' : c = a * p * c + y := by
    rw [show (y : ℂ) = _ from hy, zsmul_eq_mul, zsmul_eq_mul, ← mul_assoc, ← add_mul]; exact_mod_cast (by rw [e]; simp : c = ((a * p + b * d : ℤ) : ℂ) * c)
  refine (congrArg v.V.valuation e').symm.not_lt (v.V.valuation.map_add_lt ?_ ((v.V.valuation_le_one y).trans_lt l)) |>.elim
  rw [map_mul, map_mul]
  exact mul_lt_of_lt_one_left (one_pos.trans l) (mul_lt_one_of_nonneg_of_lt_one_right ((v.V.valuation_le_one_iff _).2 (intCast_mem _ a)) zero_le v.lt)
theorem aux_eq_lem_12777 {c : ℂ} (h : c ∈ aux_sym_4014) (z : c ≠ 0) : aux_sym_298 fun _ v => v.V.valuation c = 1 := of_prime_lem_42 (aux_lem_18178 (mem_of_complex_lem_72 h) (mem_of_complex_lem_72 (inv_mem h))) fun _ v _ a =>
  ((v.V.valuation_le_one_iff _).2 a.1).antisymm ((inv_le_one₀ (v.V.valuation.pos_iff.2 z)).1 (map_inv₀ v.V.valuation c ▸ (v.V.valuation_le_one_iff _).2 a.2))
theorem aux_mem_lem_733 (n : ℕ) (h : 0 < N) : aux_sym_298 fun p _ => ∀ j, N ^ j ∈ auxDef_501 n p :=
  of_prime_lem_42 (aux_lem_3875 (N := ∏ l ∈ N.primeFactors, l * Nat.card (GL (Fin n) (ZMod l))) (Finset.prod_pos fun l m =>
    haveI := Fact.mk (Nat.prime_of_mem_primeFactors m); Nat.mul_pos (NeZero.pos l) Nat.card_pos)) fun _ _ _ k j =>
    ⟨pow_pos h j, fun l a b c => k (c.trans (Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.2 ⟨a, a.dvd_of_dvd_pow b, h.ne'⟩)))⟩
theorem exists_of_complex_lem_35 {Q : ℕ → ValuationSubring ℂ → Prop} (h : aux_sym_3372 P) (k : aux_sym_3372 Q) : ∃ p V, P p V ∧ Q p V := by
  obtain ⟨M, a, h⟩ := h
  obtain ⟨N, b, k⟩ := k
  obtain ⟨p, l, hp⟩ := Nat.exists_infinite_primes (M + N)
  obtain ⟨V, -, c⟩ := Ideal.image_subset_nonunits_valuationSubring (A := (⊥ : Subring ℂ)) (Ideal.span {(p : (⊥ : Subring ℂ))}) fun t => by
    obtain ⟨⟨_, z, rfl⟩, e⟩ := (Ideal.span_singleton_eq_top.1 t).exists_right_inv
    exact (Nat.prime_iff_prime_int.1 hp).not_dvd_one ⟨z, by exact_mod_cast (show (p : ℂ) * z = 1 from congrArg Subtype.val e).symm⟩
  have t : V.valuation p < 1 := V.mem_nonunits_iff.1 (c ⟨p, Ideal.mem_span_singleton_self _, rfl⟩)
  exact ⟨p, V, h p hp (Nat.not_dvd_of_pos_of_lt a (by omega)) V t, k p hp (Nat.not_dvd_of_pos_of_lt b (by omega)) V t⟩
end

section
variable {σ σ' : Type} {V : ValuationSubring ℂ} {F : MvPowerSeries σ ℂ}
theorem aux_lem_8164 (c : σ) (F G : MvPowerSeries σ ℂ) : coeff (.single c 1) (F * G) =
    constantCoeff F * coeff (.single c 1) G + constantCoeff G * coeff (.single c 1) F := by
  classical
  rw [coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map, Finset.Nat.antidiagonal_succ]
  simp [mul_comm]
theorem aux_lem_24556 (c : σ) (a : ℂ) : coeff (.single c 1) (C a : MvPowerSeries σ ℂ) = 0 := by
  classical
  rw [coeff_C, ite_eq_right (by simp)]
theorem aux_iff_lem_1414 : aux_sym_4592 V F ↔ F ∈ (map V.subtype).range := ⟨fun h => ⟨fun d => ⟨_, h d⟩, rfl⟩, fun ⟨G, e⟩ d => e ▸ (coeff d G).2⟩
theorem aux_lem_3276 [Finite σ] {u : σ → MvPowerSeries σ' ℂ} (h : ∀ b, constantCoeff (u b) = 0) (a : ∀ b, aux_sym_4592 V (u b)) (b : aux_sym_4592 V F) :
    aux_sym_4592 V (subst u F) := by
  obtain ⟨u, rfl⟩ : ∃ u' : σ → MvPowerSeries σ' V, u = fun b => map V.subtype (u' b) := ⟨fun b d => ⟨_, a b d⟩, rfl⟩
  obtain ⟨F, rfl⟩ := aux_iff_lem_1414.1 b
  exact aux_iff_lem_1414.2 ⟨_, map_subst (hasSubst_of_constantCoeff_zero fun b => Subtype.ext (h b)) _⟩
theorem aux_lem_11350 (h : aux_sym_4592 V F) (u : V.valuation (constantCoeff F) = 1) : ∃ G, aux_sym_4592 V G ∧ F * G = 1 := by
  obtain ⟨F, rfl⟩ := aux_iff_lem_1414.1 h
  obtain ⟨G, e⟩ := (isUnit_iff_constantCoeff.2 ((V.valuation_eq_one_iff (constantCoeff F)).2 u)).exists_right_inv
  exact ⟨_, aux_iff_lem_1414.2 ⟨G, rfl⟩, by rw [← map_mul, e, map_one]⟩
theorem aux_sym_204 {G : Type} [Group G] {H K : Subgroup G} {S : Set G} (f : S.Finite) (h : ∀ g ∈ H, ∃ t ∈ S, t ∈ H ∧ g * t⁻¹ ∈ K) :
    (K ⊓ H).relIndex H ≠ 0 := by
  have := (f.inter_of_left H).to_subtype
  have := Finite.of_surjective (fun t : ↥(S ∩ H) => (QuotientGroup.mk ⟨t.1, t.2.2⟩⁻¹ : H ⧸ K.subgroupOf H)) fun g => by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
    obtain ⟨t, a, b, c⟩ := h _ (inv_mem g.2)
    exact ⟨⟨t, a, b⟩, (QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 c)).symm⟩
  rw [Subgroup.inf_relIndex_right]
  exact Subgroup.index_ne_zero_of_finite
def aux_sym_1951 {G G' : Type} [Group G] [Group G'] {n n' : ℕ} (μ : G →* aux_sym_5046 n ℚ) (μ' : G' →* aux_sym_5046 n' ℚ) (φ : Matrix (Fin n) (Fin n') ℚ) (Δ : Subgroup G) :
    Subgroup G' where
  carrier := {g | ∃ η ∈ Δ, μ η * φ = φ * μ' g}
  one_mem' := ⟨1, one_mem _, by simp⟩
  mul_mem' := fun ⟨_, a, e⟩ ⟨_, b, f⟩ => ⟨_, mul_mem a b, by rw [map_mul, map_mul, Matrix.mul_assoc, f, ← Matrix.mul_assoc, e, Matrix.mul_assoc]⟩
  inv_mem' := fun {g} ⟨η, a, e⟩ => ⟨_, inv_mem a, by
    rw [← Matrix.mul_one (_ * φ), ← map_one μ', ← mul_inv_cancel g, map_mul, Matrix.mul_assoc, ← Matrix.mul_assoc φ, ← e, Matrix.mul_assoc,
      ← Matrix.mul_assoc, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mul]⟩
end

variable {T T' : aux_sym_6157} {m : T.aux_sym_6412} {m' : T'.aux_sym_6412} {V : ValuationSubring ℂ} {p j j' : ℕ} {A Δ : Subgroup T.G} {x : T.X} {y : T'.X} {f f' : T.R} {t : ℂˣ}
theorem aux_mem_lem_769 (h : m.aux_sym_3628 V x) (a : f ∈ m.B V A) : T.ev x f ∈ V := m.aux_mem_lem_276 (T.ev x : T.R →+* ℂ) V (m.aux_mem_lem_930 h.1) (m.aux_sym_7997.1 a).2
theorem aux_lem_2089 {B : Subgroup T.G} (h : A ≤ B) (a : f ∈ m.B V B) : f ∈ m.B V A := m.aux_sym_7997.2 ((m.aux_sym_7997.1 a).imp_left fun b g k => b g (h k))
theorem aux_sym_4673 (t : ℂˣ) (x : T.X) (i : m.κ) : T.ev (t • x) (m.z i) = t * T.ev x (m.z i) := (m.aux_sym_7014 i t x).trans (by rw [pow_one])
theorem aux_eq_lem_9302 (h : T.aux_sym_235 j f) (v : V.valuation t.1 = 1) (x : T.X) : V.valuation (T.ev (t • x) f) = V.valuation (T.ev x f) :=
  (congrArg _ (h t x)).trans (by rw [map_mul, map_pow, v, one_pow, one_mul])
theorem aux_sym_2531 (h : m.aux_sym_3628 V x) (v : V.valuation t.1 = 1) : m.aux_sym_3628 V (t • x) := ⟨fun i => (V.valuation_le_one_iff _).1
  ((aux_eq_lem_9302 (m.aux_sym_7014 i) v x).trans_le ((V.valuation_le_one_iff _).2 (h.1 i))), h.2.imp fun c k => ⟨k.1, (aux_eq_lem_9302 (m.aux_lem_1806 c) v x).trans k.2⟩⟩
theorem aux_decl_429 {c : m.κ →₀ ℕ} (k : c ∈ m.χ) : c.support.Nonempty :=
  Finsupp.support_nonempty_iff.2 (by rintro rfl; exact m.aux_sym_9719.1.ne (by simpa using m.aux_sym_9719.2 _ k))
theorem aux_sym_1398 (m : T.aux_sym_6412) (x : T.X) : ∃ i, T.ev x (m.z i) ≠ 0 :=
  let ⟨_, k, n⟩ := ((m.aux_sym_8060 _).1 ⟨x, rfl⟩).1; (aux_decl_429 k).imp n
theorem aux_eq_lem_12475 (h : m.aux_sym_3628 V x) : ∃ i, V.valuation (T.ev x (m.z i)) = 1 := by
  obtain ⟨c, k, u⟩ := h.2
  obtain ⟨i, r⟩ := aux_decl_429 k
  refine ⟨i, ((V.valuation_le_one_iff _).2 (h.1 i)).antisymm (not_lt.1 fun l => u.not_lt ?_)⟩
  rw [aux_sym_6412.aux_sym_176, ← Finsupp.mul_prod_erase c i _ r, map_mul, map_mul, map_pow, map_pow]
  exact mul_lt_one_of_nonneg_of_lt_one_left zero_le (pow_lt_one₀ zero_le l (Finsupp.mem_support_iff.1 r))
    ((V.valuation_le_one_iff _).2 (m.aux_mem_lem_930 (K := ⊤) h.1 _ (m.aux_mem_lem_1651 V _)))
theorem aux_sym_3047 (h : m.aux_sym_3628 V x) {s : ℂ} (k : ∀ i, s * T.ev x (m.z i) ∈ V) : V.valuation s ≤ 1 := by
  obtain ⟨i, u⟩ := aux_eq_lem_12475 h
  have := (V.valuation_le_one_iff _).2 (k i)
  rwa [map_mul, u, mul_one] at this
theorem aux_lem_21797 (h : m.aux_sym_3628 V x) (k : m.aux_sym_3628 V (t • x)) : V.valuation t.1 = 1 := (aux_sym_3047 h fun i => aux_sym_4673 t x i ▸ k.1 i).antisymm
  ((inv_le_one₀ (V.valuation.pos_iff.2 t.ne_zero)).1 (map_inv₀ V.valuation t.1 ▸ aux_sym_3047 k fun i => by
    rw [aux_sym_4673, inv_mul_cancel_left₀ t.ne_zero]; exact h.1 i))
theorem aux_sym_1588 (h : m.auxDef_5809 V) (x : T.X) : ∃ t : ℂˣ, m.aux_sym_3628 V (t • x) := by
  obtain ⟨i₀, n⟩ := aux_sym_1398 m x
  obtain ⟨i, -, l⟩ := Finset.univ.exists_max_image (fun i => V.valuation (T.ev x (m.z i))) ⟨i₀, Finset.mem_univ _⟩
  have q := (V.valuation.pos_iff.2 n).trans_le (l i₀ (Finset.mem_univ _))
  have q' := V.valuation.pos_iff.1 q
  have a : ∀ k, T.ev ((Units.mk0 _ q')⁻¹ • x) (m.z k) ∈ V := fun k => (V.valuation_le_one_iff _).1 (by
    rw [aux_sym_4673, map_mul, Units.val_inv_eq_inv_val, map_inv₀]; exact inv_mul_le_one_of_le₀ (l k (Finset.mem_univ _)) zero_le)
  obtain ⟨N, b, e⟩ := h i
  refine ⟨_, a, by_contra fun k => ?_⟩
  have := congrArg (fun f => V.valuation (T.ev ((Units.mk0 _ q')⁻¹ • x) f)) e
  simp only [map_pow, aux_sym_4673, Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_cancel₀ q', map_one, one_pow, map_sum] at this
  refine this.symm.not_lt (V.valuation.map_sum_lt one_ne_zero fun c u => ?_)
  rw [map_mul, map_mul]
  exact mul_lt_one_of_nonneg_of_lt_one_right ((V.valuation_le_one_iff _).2 (m.aux_mem_lem_930 a _ (b c).2)) zero_le
    (((V.valuation_le_one_iff _).2 (m.aux_mem_lem_930 (K := ⊤) a _ (m.aux_mem_lem_1651 V _))).lt_of_ne fun z => k ⟨c, u, z⟩)
theorem aux_sym_138 (h : m.AuxNs243 aux_sym_4014 x) (f : T.R) : T.ev x f ∈ aux_sym_4014 := by
  have a : ∀ a ∈ m.A ⊤ ⊤, T.ev x a ∈ aux_sym_4014 := m.aux_sym_4136 (S := aux_sym_4014.toSubalgebra.toSubring.comap (T.ev x : T.R →+* ℂ))
    (fun c _ => show T.ev x _ ∈ aux_sym_4014 from (T.ev x).commutes c ▸ c.2) h
  have : IsIntegral aux_sym_4014 (T.ev x f) := (m.aux_lem_5776 f).map_of_comp_eq
    (((T.ev x : T.R →+* ℂ).comp (m.A ⊤ ⊤).subtype).codRestrict aux_sym_4014 fun b => a b b.2) (T.ev x : T.R →+* ℂ) rfl
  exact mem_algebraicClosure_iff'.2 (isIntegral_trans _ this)
theorem aux_decl_266 (u0 : aux_sym_7338) (G : AuxStruct77 m V p) {I τ} (c : auxDef_1495 m V x I τ) {γ : ℂ → T.X} (e : γ 0 = x)
    (h : ∀ j f, T.aux_sym_235 j f → DifferentiableAt ℂ (fun s => T.ev (γ s) f) 0) (f : T.R) :
    deriv (fun s => T.ev (γ s) f) 0 = ∑ b, coeff (.single b 1) (τ f) * deriv (fun s => T.ev (γ s) (m.z (I b))) 0 := by
  classical
  have d : ∀ f, DifferentiableAt ℂ (fun s => T.ev (γ s) f) 0 := fun f => by
    obtain ⟨N, g, a, rfl⟩ := T.aux_sym_8744 f
    simp only [map_sum]
    exact .fun_sum fun j _ => h j _ (a j)
  obtain ⟨a, k, u⟩ := c.2.1
  letI : Module T.R ℂ := Module.compHom ℂ (T.ev x : T.R →+* ℂ)
  obtain ⟨N, z⟩ := (u0 T m V p G a k I ℂ).1 (AddMonoidHom.mk' (fun f => deriv (fun s => T.ev (γ s) f) 0 -
    ∑ b, coeff (.single b 1) (τ f) * deriv (fun s => T.ev (γ s) (m.z (I b))) 0) fun f g => by
      simp only [map_add, deriv_fun_add (d f) (d g), add_mul, Finset.sum_add_distrib]; ring) (fun f g => by
      show _ - _ = T.ev x f * (_ - _) + T.ev x g * (_ - _)
      simp only [map_mul, deriv_fun_mul (d f) (d g), aux_lem_8164, c.2.2.1, e, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]; ring)
    (fun a => by
      show (_ - _ : ℂ) = 0
      simp only [AlgHom.commutes, deriv_const, show algebraMap aux_sym_4014 (AuxNs30 T ℂ) a = C (algebraMap aux_sym_4014 ℂ a) from rfl, aux_lem_24556]; simp)
    (fun b => by
      show (_ - _ : ℂ) = 0
      simp [c.2.2.2, aux_lem_24556, coeff_X, Finsupp.single_left_inj]) f
  exact sub_eq_zero.1 ((mul_eq_zero.1 z).resolve_left fun t => by simp [pow_eq_zero_iff'.1 ((map_pow (T.ev x) _ N).symm.trans t)] at u)

variable (L : aux_sym_8736 T T')
theorem aux_eq_lem_8344 {a} (e : t.1 = L.s a y) (f : T.R) : T'.ev y (L.lam a f) = T.ev (t • L.l y) f := by
  obtain ⟨N, g, b, rfl⟩ := T.aux_sym_8744 f
  simp only [map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [(L.ev.2 a j _ (b j)).2, ← e]; exact (b j t _).symm
variable (sub : auxDef_6731) (inj : auxDef_3965) (G : AuxStruct77 m V p) (b : ∀ a, ∀ f ∈ m.B V ⊥, L.lam a f ∈ m'.B V ⊥)
  (q : ∀ y, m'.aux_sym_3628 V y → ∃ a, ∃ t : ℂˣ, t.1 = L.s a y ∧ m.aux_sym_3628 V (t • L.l y)) (aux_sym_6690 : ∀ a i y I τ, auxDef_1495 m' V y I τ → aux_sym_4592 V (τ (L.lam a (m.z i))))
include sub inj G q aux_sym_6690
theorem aux_lem_24426 (d : T.aux_sym_235 j f) (h : ∀ y I τ, auxDef_1495 m V y I τ → aux_sym_4592 V (τ f)) (a) {I τ} (c : auxDef_1495 m' V y I τ) : aux_sym_4592 V (τ (L.lam a f)) := by
  obtain ⟨a₀, t, e, k⟩ := q y c.1
  obtain ⟨I₀, τ₀, c₀⟩ := (inj T m V p G _).1 k
  obtain ⟨u, u1, aux_sym_8753⟩ := c₀.2.1
  have c0 : ∀ f, constantCoeff (τ (L.lam a₀ f)) = T.ev (t • L.l y) f := fun f => (c.2.2.1 _).trans (aux_eq_lem_8344 L e f)
  have s : aux_sym_4592 V (τ (L.lam a₀ f)) := Eq.mpr (congrArg (aux_sym_4592 V) (sub T m V p G u u1 _ I₀ τ₀ (fun z => by simp [z] at aux_sym_8753) c₀.2.2 _ (τ.comp (L.lam a₀)) c0 f))
    (aux_lem_3276 (fun b => (map_sub _ _ _).trans (sub_eq_zero.2 (c0 _))) (fun b => aux_iff_lem_1414.2 (sub_mem (aux_iff_lem_1414.1 (aux_sym_6690 _ _ _ _ _ c)) ⟨C ⟨_, k.1 _⟩, map_C _ _⟩))
      (h _ _ _ c₀))
  obtain ⟨i, r⟩ := aux_eq_lem_12475 k
  obtain ⟨F, aux_sym_5369, aux_sym_4354⟩ := aux_lem_11350 (aux_sym_6690 a₀ i _ _ _ c) (c0 _ ▸ r)
  have w : L.lam a f * L.lam a₀ (m.z i) ^ j = L.lam a₀ f * L.lam a (m.z i) ^ j := aux_eq_lem_11073 fun y => by
    simp only [map_mul, map_pow, (L.ev.2 _ j f d).2, (L.ev.2 _ 1 _ (m.aux_sym_7014 i)).2]; ring
  rw [← mul_one (τ _), ← one_pow (M := AuxNs30 T' ℂ) j, ← aux_sym_4354, mul_pow, ← mul_assoc, ← map_pow, ← map_mul, w, map_mul, map_pow]
  exact aux_iff_lem_1414.2 (mul_mem (mul_mem (aux_iff_lem_1414.1 s) (pow_mem (aux_iff_lem_1414.1 (aux_sym_6690 _ _ _ _ _ c)) j)) (pow_mem (aux_iff_lem_1414.1 aux_sym_5369) j))
include b
theorem aux_sym_209 (aux_sym_8217 : subgroupDef_21) (G' : AuxStruct77 m' V p) {Δ₁ Δ' : Subgroup T'.G} (K : aux_sym_7328 m V Δ) (aux_sym_3843 : m.aux_sym_3628 V x) (K' : aux_sym_7328 m' V Δ₁) (le : m'.Γ ≤ Δ₁)
    (aux_sym_10818 : m'.aux_sym_3628 V y) (aux_sym_9054 : aux_sym_10647 m' V Δ₁ y) (cp : m'.auxDef_5809 V) (ry : m'.AuxNs243 aux_sym_4014 y) (aux_sym_9982 : (Δ' ⊓ Δ₁).relIndex Δ₁ ≠ 0)
    (eq : ∀ η' ∈ Δ', ∃ η ∈ Δ, ∀ t : ℂˣ, ∃ u : ℂˣ, L.l (t • η' • y) = u • η • x) (a : f ∈ m.B V ⊥) (a' : f' ∈ m.B V ⊥) (d : T.aux_sym_235 j f)
    (d' : T.aux_sym_235 j' f') (h : ∀ y I τ, auxDef_1495 m V y I τ → aux_sym_4592 V (τ f) ∧ aux_sym_4592 V (τ f')) (aux_sym_7754 : AuxNs6466 V Δ x (f * f')) :
    (∀ a, auxDef_2385 m' V (L.lam a f)) ∨ ∀ a, auxDef_2385 m' V (L.lam a f') := by
  refine forall_or_right.1 fun i => forall_or_left.1 fun i' => ((aux_sym_8217 T' m' V p G').2 Δ₁ y K' le aux_sym_10818 aux_sym_9054).2 cp ry _ aux_sym_9982 _ (b i f a) _ (b i' f' a')
    (fun y I τ c _ => ⟨aux_lem_24426 L sub inj G q aux_sym_6690 d (fun y I τ c => (h y I τ c).1) i c, aux_lem_24426 L sub inj G q aux_sym_6690 d' (fun y I τ c => (h y I τ c).2) i' c⟩)
    fun η' k t v => ?_
  obtain ⟨η, k', e⟩ := eq η' k.1
  obtain ⟨u, e⟩ := e t
  have r := aux_sym_2531 (((K' η' k.2).1.2 y).2 aux_sym_10818) v
  generalize t • η' • y = y at e r
  obtain ⟨-, t, -, s⟩ := q y r
  have w : ∀ i j f, T.aux_sym_235 j f → T'.ev y (L.lam i f) = (L.s i y / t) ^ j * T.ev (t • L.l y) f := fun i j f d => by
    rw [(L.ev.2 i j f d).2, show T.ev (t • L.l y) f = _ from d t _, ← mul_assoc, ← mul_pow, div_mul_cancel₀ _ t.ne_zero]
  have w' : ∀ i j, V.valuation ((L.s i y / t) ^ j) ≤ 1 := fun i j => (map_pow _ _ _).trans_le (pow_le_one₀ zero_le (aux_sym_3047 s fun k => by
    simpa only [w i 1 _ (m.aux_sym_7014 k), pow_one] using aux_mem_lem_769 r (b i _ (m.aux_le_lem_1756 bot_le (m.aux_mem_lem_1810 V k)))))
  rw [map_mul, w i j f d, w i' j' f' d', mul_mul_mul_comm, ← map_mul, map_mul, map_mul]
  rw [e, smul_smul] at s ⊢
  exact mul_lt_one_of_nonneg_of_lt_one_right (mul_le_one' (w' _ _) (w' _ _)) zero_le (aux_sym_7754 η k' _ (aux_lem_21797 (((K η k').1.2 x).2 aux_sym_3843) s))

end aux_sym_6671.aux_sym_3000.aux_sym_3159

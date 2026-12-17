import Proofs.IntermediateField.IntermediateFieldMvpolyMatrixEqZero5

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_6671.aux_sym_67.W
open Polynomial Set Function aux_sym_6671.AuxNs6506 aux_sym_6671.aux_sym_4702
variable {a : aux_sym_3344} {k j : ℕ} {h : a.H} {γ : a.G}

def aux_sym_43 {F M : Type} [CommRing F] [CommRing M] (π : F →+* M) (u : M) : F[X] →+* M[X] :=
  (compRingHom (C u * X)).comp (mapRingHom π)
theorem coeff_eq_of_poly_ring_hom_lem {F M : Type} [CommRing F] [CommRing M] (π : F →+* M) (u : M) (P : F[X]) (i : ℕ) :
    (aux_sym_43 π u P).coeff i = π (P.coeff i) * u ^ i := by simp [aux_sym_43]
theorem eq_of_ring_hom_lem_139 {F M : Type} [CommRing F] [CommRing M] (π : F →+* M) (u : M) (x : F) (i : ℕ) :
    aux_sym_43 π u (monomial i x) = monomial i (π x * u ^ i) := Polynomial.ext fun l => by
  rw [coeff_eq_of_poly_ring_hom_lem, coeff_monomial, coeff_monomial]
  split_ifs with e <;> simp [e]
theorem aux_sym_874 {Q : a.H[X]} (h : ∀ y (s : ℂˣ), Q.eval₂ (a.ev y).toRingHom s = 0) : Q = 0 := Polynomial.ext fun i => aux_sym_8264 fun y => by
  simpa using congrArg (fun p : ℂ[X] => p.coeff i) (eq_zero_of_infinite_isRoot (Q.map (a.ev y).toRingHom)
    ((finite_singleton (0 : ℂ)).infinite_compl.mono fun s v => (eval_map _ _).trans (h y (Units.mk0 s v))))

namespace aux_sym_7370
variable (S : aux_sym_7370 a k)
theorem alg_hom_complex_lem_11 (c : aux_sym_4014) : S.aux_sym_3410 (k * 0) (algebraMap aux_sym_4014 _ c) (algebraMap ℂ _ c.1) := by
  rw [aux_sym_3410, mul_zero, pow_zero, mul_one, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]; rfl
def R : Subalgebra aux_sym_4014 S.F[X] :=
  { (mapRingHom S.ι).range.comap (aux_sym_43 S.ψ (S.ω ^ k)) with
    algebraMap_mem' := fun c => ⟨C (algebraMap ℂ _ c.1), (map_C _).trans ((congrArg C ((S.alg_hom_complex_lem_11 c).trans (by
      rw [pow_mul]))).trans (eq_of_ring_hom_lem_139 _ _ _ 0).symm)⟩ }
theorem aux_eq_lem_12306 : ∃ r : S.R →+* a.H[X], ∀ P, (r P).map S.ι = aux_sym_43 S.ψ (S.ω ^ k) P.1 :=
  aux_sym_111 (α := mapRingHom S.ι) (map_injective _ S.inj) ((aux_sym_43 S.ψ (S.ω ^ k)).comp S.R.val.toRingHom) fun P => P.2
def r : S.R →+* a.H[X] := S.aux_eq_lem_12306.choose
variable {S} {x : S.F} {P : S.R} {π π' : S.F →+* S.F}
theorem aux_iff_lem_444 {P : S.F[X]} : P ∈ S.R ↔ ∀ i, ∃ h, S.aux_sym_3410 (k * i) (P.coeff i) h :=
  (lifts_iff_coeff_lifts (f := S.ι) _).trans (forall_congr' fun i => by rw [coeff_eq_of_poly_ring_hom_lem, ← pow_mul]; rfl)
theorem coeff_lem_34 (P : S.R) (i : ℕ) : S.aux_sym_3410 (k * i) (P.1.coeff i) ((S.r P).coeff i) := by
  rw [aux_sym_3410, ← coeff_map, pow_mul, ← coeff_eq_of_poly_ring_hom_lem]; exact congrArg (·.coeff i) (S.aux_eq_lem_12306.choose_spec P)
theorem aux_sym_3410.co (u : S.aux_sym_3410 (k * j) x h) (i : ℕ) : S.aux_sym_3410 (k * i) ((monomial j x).coeff i) ((monomial j h).coeff i) := by
  rw [coeff_monomial, coeff_monomial]
  split_ifs with e
  exacts [e ▸ u, by simp [aux_sym_3410]]
def aux_sym_3410.aux_sym_176 (u : S.aux_sym_3410 (k * j) x h) : S.R := ⟨monomial j x, aux_iff_lem_444.2 fun i => ⟨_, u.co i⟩⟩
theorem aux_eq_lem_2432 (P : S.R) : P = ∑ i ∈ Finset.range (P.1.natDegree + 1), (coeff_lem_34 P i).aux_sym_176 :=
  Subtype.ext (P.1.as_sum_range.trans (map_sum S.R.val (fun i => (coeff_lem_34 P i).aux_sym_176) _).symm)
theorem aux_lem_19358 {P : S.F[X]} (h : IsIntegral S.R P) : P ∈ S.R := aux_iff_lem_444.2 fun i => by
  let := Polynomial.algebra a.H S.M
  have := (h.map_of_comp_eq S.r (aux_sym_43 S.ψ (S.ω ^ k)) (RingHom.ext S.aux_eq_lem_12306.choose_spec)).coeff i
  rw [coeff_eq_of_poly_ring_hom_lem, ← pow_mul] at this
  exact IsIntegrallyClosed.isIntegral_iff.1 this
theorem ne_zero_of_poly_lem_30 (P : S.F[X]) : ∃ g : S.R, g.1 ≠ 0 ∧ P * g ∈ S.R := by
  induction P using Polynomial.induction_on' with
  | add _ _ u v =>
    obtain ⟨g, aux_sym_6713, u⟩ := u
    obtain ⟨f, aux_sym_1305, v⟩ := v
    exact ⟨g * f, mul_ne_zero aux_sym_6713 aux_sym_1305, by
      convert add_mem (mul_mem u f.2) (mul_mem v g.2) using 1
      rw [MulMemClass.coe_mul]; ring⟩
  | monomial j x =>
    obtain ⟨-, -, -, y, h, aux_sym_3129, r, -⟩ := S.aux_sym_344
    obtain ⟨i, b, aux_sym_3389, ⟨_, u⟩, _, v⟩ := S.aux_lem_10948 (x / y ^ j)
    refine ⟨u.aux_sym_176, (monomial_eq_zero_iff _ _).not.2 aux_sym_3389, ?_⟩
    convert mul_mem (r.pow j).aux_sym_176.2 v.aux_sym_176.2 using 1
    simp only [aux_sym_3410.aux_sym_176, monomial_mul_monomial, ← mul_assoc, mul_div_cancel₀ _ (pow_ne_zero j aux_sym_3129)]
variable (S)
def X (_ : aux_sym_7370 a k) : Type := ℂˣ × a.Y
def aux_decl_215 (γ : a.G) (y : a.Y) : ℂˣ := Units.mk0 _ (aux_ne_zero_lem_550 S.aux_sym_7843 γ (γ • y)) ^ k
instance : MulAction ℂˣ S.X where
  smul s x := (s * x.1, x.2)
  one_smul _ := Prod.ext (one_mul _) rfl
  mul_smul _ _ _ := Prod.ext (mul_assoc _ _ _) rfl
theorem aux_lem_16902 (γ β : a.G) (y : a.Y) : S.aux_decl_215 (γ * β) y = S.aux_decl_215 β y * S.aux_decl_215 γ (β • y) := Units.ext (by
  simp [aux_decl_215, S.aux_sym_7843.2, mul_smul, a.aux_sym_2015, mul_pow, mul_comm])
instance : MulAction a.G S.X where
  smul γ x := (x.1 / S.aux_decl_215 γ x.2, γ • x.2)
  one_smul _ := Prod.ext (div_eq_self.2 (Units.ext (by simp [aux_decl_215, S.aux_sym_7843.1]))) (one_smul _ _)
  mul_smul _ _ _ := Prod.ext ((congrArg _ (S.aux_lem_16902 _ _ _)).trans (div_div _ _ _).symm) (mul_smul _ _ _)
variable {S}
theorem aux_eq_lem_5643 (u : S.aux_sym_3410 (k * j) x h) (e : P.1 = monomial j x) : S.r P = monomial j h :=
  Polynomial.ext fun i => ((coeff_lem_34 P i).eq (u.co i)).2 (congrArg (·.coeff i) e)
def ev (y : S.X) : S.R →ₐ[aux_sym_4014] ℂ := ⟨(eval₂RingHom (a.ev y.2).toRingHom y.1.1).comp S.r, fun c =>
  (congrArg (eval₂ _ _) (aux_eq_lem_5643 (S.alg_hom_complex_lem_11 c) rfl)).trans ((eval₂_C _ _).trans ((a.ev y.2).commutes _))⟩
theorem aux_eq_lem_13738 (u : S.aux_sym_3410 (k * j) x h) (e : P.1 = monomial j x) (y : S.X) : ev y P = a.ev y.2 h * y.1.1 ^ j :=
  (congrArg (eval₂ _ _) (aux_eq_lem_5643 u e)).trans (eval₂_monomial _ _)
theorem aux_sym_92 : aux_sym_10576 j (ev · P) ↔ ∃ x h, S.aux_sym_3410 (k * j) x h ∧ P.1 = monomial j x := by
  refine ⟨fun u => ⟨_, _, coeff_lem_34 P j, Polynomial.ext fun i => ?_⟩, fun ⟨x, h, u, e⟩ s y => ?_⟩
  · have := sub_eq_zero.1 (aux_sym_874 (Q := S.r P - monomial j ((S.r P).eval 1)) fun y s => by
      rw [eval₂_sub, eval₂_monomial, ← eval₂_at_one, mul_comm, sub_eq_zero]
      exact (congrArg (fun t : ℂˣ => eval₂ _ t.1 _) (mul_one s).symm).trans (u s (1, y)))
    rw [coeff_monomial]
    split_ifs with e
    exacts [e ▸ rfl, (coeff_lem_34 P i).z.1 (by rw [this, coeff_monomial, if_neg e])]
  · simp only [aux_eq_lem_13738 u e]
    exact (congrArg _ (mul_pow _ _ _)).trans (mul_left_comm _ _ _)
theorem aux_sym_294 (s : Set S.R) (h : LinearIndepOn aux_sym_4014 id s) : LinearIndepOn ℂ (fun f x => ev x f) s :=
  linearIndepOn_iff'.2 fun t c u e i m => (Module.forall_dual_apply_eq_zero_iff aux_sym_4014 _).1 fun Λ => by
    have := aux_sym_874 (Q := ∑ b ∈ t, C (algebraMap ℂ _ (c b)) * S.r b) fun y s => by
      rw [eval₂_finsetSum]
      refine (Finset.sum_congr rfl fun b _ => ?_).trans ((Finset.sum_apply (show S.X from (s, y)) t _).symm.trans (congrFun e _))
      rw [eval₂_mul, eval₂_C]
      exact congrArg (· * _) ((a.ev y).commutes _)
    refine linearIndepOn_iff'.1 h t (fun b => Λ (c b)) u (Subtype.ext (Polynomial.ext fun l => ?_)) i m
    simpa using aux_decl_142 (fun b => coeff_lem_34 b l) (s := t) (c := c) (by
      simpa [Algebra.smul_def] using congrArg (·.coeff l) this) Λ
abbrev aux_sym_8248 (π : S.F →+* S.F) : S.F[X] →+* S.F[X] := aux_sym_43 π (S.aux_sym_211 π ^ k)
theorem aux_eq_lem_8616 {h_step_53238 : S.F →+* S.F} (e : ∀ x, π (π' x) = h_step_53238 x) (P : S.F[X]) : aux_sym_8248 π (aux_sym_8248 π' P) = aux_sym_8248 h_step_53238 P :=
  Polynomial.ext fun i => by
    rw [coeff_eq_of_poly_ring_hom_lem, coeff_eq_of_poly_ring_hom_lem, coeff_eq_of_poly_ring_hom_lem, show S.aux_sym_211 h_step_53238 = S.aux_sym_211 π * π (S.aux_sym_211 π') by simp only [aux_sym_211, ← e]; exact S.eq_of_ring_hom_lem_212 π _, ← e]
    simp only [map_mul, map_pow]
    ring
theorem eq_of_poly_coeff_lem_18 {P : S.F[X]} (e : ∀ b, π (S.t b) = S.t b) (e' : ∀ i, π (P.coeff i) = P.coeff i) : aux_sym_8248 π P = P :=
  Polynomial.ext fun i => by simp [coeff_eq_of_poly_ring_hom_lem, S.eq_of_ring_hom_lem_284 e, e']
def aux_decl_416 (e : ∀ x, π (π' x) = x) (e' : ∀ x, π' (π x) = x) (m : ∀ P ∈ S.R, aux_sym_8248 π P ∈ S.R) (m' : ∀ P ∈ S.R, aux_sym_8248 π' P ∈ S.R) :
    S.R ≃+* S.R := .ofRingHom ((aux_sym_8248 π).restrict _ _ m) ((aux_sym_8248 π').restrict _ _ m')
  (RingHom.ext fun P => Subtype.ext ((aux_eq_lem_8616 (h_step_53238 := .id _) e P.1).trans (eq_of_poly_coeff_lem_18 (fun _ => rfl) fun _ => rfl)))
  (RingHom.ext fun P => Subtype.ext ((aux_eq_lem_8616 (h_step_53238 := .id _) e' P.1).trans (eq_of_poly_coeff_lem_18 (fun _ => rfl) fun _ => rfl)))
theorem aux_eq_lem_12270 (γ β : a.G) (x : S.F) : S.π γ (S.π β x) = S.π (γ * β) x := S.ψ.injective (by simp [S.fld_2406])
theorem aux_eq_lem_7758 (x : S.F) : S.π 1 x = x := S.ψ.injective (by simp [S.fld_2406])
theorem alg_hom_eq_lem_276 (γ : a.G) (c : aux_sym_4014) : S.π γ (algebraMap aux_sym_4014 _ c) = algebraMap aux_sym_4014 _ c := S.ψ.injective (by
  rw [S.fld_2406, ← IsScalarTower.algebraMap_apply]; exact (S.ρ γ).commutes c.1)
theorem aux_mem_lem_1881 (γ : a.G) : ∀ P ∈ S.R, aux_sym_8248 (S.π γ) P ∈ S.R := fun P u => aux_iff_lem_444.2 fun i => ⟨_, by
  rw [coeff_eq_of_poly_ring_hom_lem, ← pow_mul]; exact (coeff_lem_34 ⟨P, u⟩ i).aux_sym_120 γ⟩
theorem aux_eq_lem_9971 (c : aux_sym_4014) : aux_sym_8248 π (algebraMap aux_sym_4014 _ c) = C (π (algebraMap aux_sym_4014 _ c)) := (eq_of_ring_hom_lem_139 _ _ _ 0).trans (by simp)
theorem eq_of_subgroup_lem_26 {A : Subgroup a.G} {w : ℕ} {f g : a.H} (u : a.AuxStruct153 A w f) (v : a.AuxStruct153 A w g) (n : g ≠ 0) (e : S.ψ x * S.ι g = S.ι f)
    (m : γ ∈ A) : S.π γ x = x := S.ψ.injective (mul_right_cancel₀ (S.aux_sym_82 n) (by
  rw [e, ← u γ m, ← v γ m, map_mul, map_mul, ← S.aux_sym_7672, ← S.aux_sym_7672, ← e, map_mul, S.fld_2406, mul_left_comm]))
variable (S)
def aux_sym_1450 : a.G →* (S.R ≃ₐ[aux_sym_4014] S.R) := .mk' (fun γ => .ofRingEquiv (f := aux_decl_416 (fun x => by rw [aux_eq_lem_12270, mul_inv_cancel, aux_eq_lem_7758])
  (fun x => by rw [aux_eq_lem_12270, inv_mul_cancel, aux_eq_lem_7758]) (aux_mem_lem_1881 γ) (aux_mem_lem_1881 γ⁻¹)) fun c => Subtype.ext ((aux_eq_lem_9971 c).trans
    (congrArg C (alg_hom_eq_lem_276 γ c)))) fun γ β => AlgEquiv.ext fun P => Subtype.ext (aux_eq_lem_8616 (aux_eq_lem_12270 γ β) P.1).symm
theorem aux_eq_lem_6440 (γ : a.G) (e : P.1 = monomial j x) : (S.aux_sym_1450 γ P).1 = monomial j (S.π γ x * S.aux_sym_211 (S.π γ) ^ (k * j)) :=
  (congrArg (aux_sym_8248 (S.π γ)) e).trans (by rw [eq_of_ring_hom_lem_139, pow_mul])
theorem aux_sym_2867 (γ : a.G) (P : S.R) (y : S.X) : ev (γ • y) (S.aux_sym_1450 γ P) = ev y P := by
  rw [aux_eq_lem_2432 P, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [aux_eq_lem_13738 ((coeff_lem_34 P i).aux_sym_120 γ) (S.aux_eq_lem_6440 γ rfl), aux_eq_lem_13738 (coeff_lem_34 P i) rfl]
  show a.ev (γ • y.2) _ * (y.1 / S.aux_decl_215 γ y.2).1 ^ i = _
  have := aux_ne_zero_lem_550 S.aux_sym_7843 γ (γ • y.2)
  simp only [map_mul, map_pow, a.aux_sym_2015, aux_decl_215, Units.val_div_eq_div_val, Units.val_pow_eq_pow_val, Units.val_mk0, div_pow, ← pow_mul]
  field_simp
theorem aux_sym_10587 (P : S.R) : ∃ A ∈ a.Op, ∀ γ ∈ A, S.aux_sym_1450 γ P = P := by
  obtain ⟨A, w, g, u, h⟩ := S.den (Sum.elim S.t fun i => P.1.coeff i) (Finset.univ.disjSum P.1.support)
  have q := fun γ (m : γ ∈ A) i v => (h i v).elim fun f e => eq_of_subgroup_lem_26 e.1.2.1 u.2.1 u.2.2 e.2 m
  refine ⟨A, u.1, fun γ m => Subtype.ext (eq_of_poly_coeff_lem_18 (P := P.1) (fun b => q γ m (.inl b) (by simp)) fun i => ?_)⟩
  by_cases z : P.1.coeff i = 0
  exacts [by rw [z, map_zero], q γ m (.inr i) (by simpa using z)]
abbrev Ω := FractionRing S.F[X]
abbrev e : S.F[X] →+* S.Ω := algebraMap _ _
theorem aux_ne_zero_lem_626 {P : S.F[X]} (h : P ≠ 0) : S.e P ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 h
theorem aux_sym_4111 : IsFractionRing S.R S.Ω := .of_field _ _ fun z => by
  obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective S.F[X] z
  obtain ⟨f, aux_sym_1305, u⟩ := ne_zero_of_poly_lem_30 p
  obtain ⟨g, aux_sym_6713, v⟩ := ne_zero_of_poly_lem_30 q
  refine ⟨⟨_, mul_mem u g.2⟩, ⟨_, mul_mem v f.2⟩, ?_⟩
  show _ = S.e (p * f * g) / S.e (q * g * f)
  rw [mul_assoc, mul_assoc, mul_comm g.1, map_mul, map_mul _ q, mul_div_mul_right _ _ (S.aux_ne_zero_lem_626 (mul_ne_zero aux_sym_1305 aux_sym_6713))]
theorem aux_sym_2804 : IsIntegrallyClosed S.R := by
  have := S.aux_sym_4111
  refine (isIntegrallyClosed_iff S.Ω).2 fun {z} u => ?_
  obtain ⟨P, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (u.tower_top (A := S.F[X]))
  exact ⟨⟨P, aux_lem_19358 (isIntegral_algebraMap_iff.1 u)⟩, rfl⟩
theorem aux_eq_lem_13749 (j : ℕ) (x y : S.F) : S.e (monomial j x) / S.e (monomial j y) = (S.e.comp C) (x / y) := by
  rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, map_mul, map_mul,
    mul_div_mul_right _ _ (S.aux_ne_zero_lem_626 (pow_ne_zero _ X_ne_zero)), map_div₀]
  rfl
theorem aux_sym_1453 (z : S.Ω) : z ∈ (S.e.comp C).range ↔ ∃ (j : ℕ) (f g : S.R), aux_sym_10576 j (ev · f) ∧ aux_sym_10576 j (ev · g) ∧ z = S.e f / S.e g := by
  refine ⟨?_, fun ⟨j, f, g, u, v, e⟩ => ?_⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨j, b, aux_sym_3389, ⟨_, u⟩, _, v⟩ := S.aux_lem_10948 x
    exact ⟨j, v.aux_sym_176, u.aux_sym_176, aux_sym_92.2 ⟨_, _, v, rfl⟩, aux_sym_92.2 ⟨_, _, u, rfl⟩, ((S.aux_eq_lem_13749 j _ b).trans (by
      rw [mul_div_cancel_right₀ _ aux_sym_3389])).symm⟩
  obtain ⟨x, -, -, u⟩ := aux_sym_92.1 u
  obtain ⟨y, -, -, v⟩ := aux_sym_92.1 v
  exact ⟨x / y, by rw [e, u, v, aux_eq_lem_13749]⟩
theorem aux_decl_33 : ∃ d : Module.Basis (Fin a.n) S.F (Derivation ℤ S.F S.F), ∀ p y, d p y = S.D p y := by
  let d : Fin a.n → Derivation ℤ S.F S.F := fun p => .mk' (AddMonoidHom.mk' _ (S.co.aux_sym_1508 p).1).toIntLinearMap
    fun x y => ((S.co.aux_sym_1508 p).2 x y).trans (congrArg _ (mul_comm _ _))
  have s : ∀ (c : Fin a.n → S.F) y, (∑ p, c p • d p) y = ∑ p, c p * S.D p y := fun c y =>
    (congrFun (map_sum Derivation.coeFnAddMonoidHom (fun p => c p • d p) _) y).trans (Finset.sum_apply _ _ _)
  exact ⟨.mk (v := d) (Fintype.linearIndependent_iff.2 fun c e b => by simpa [e, S.co.dt] using (s c (S.t b)).symm)
    fun δ _ => (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun b => δ (S.t b), Derivation.ext fun y => (s _ y).trans
      (S.co.aux_decl_49 (i := .id _) ⟨by simp, by simp [mul_comm]⟩ injective_id y).symm⟩,
    fun p y => by rw [Module.Basis.mk_apply]; rfl⟩
theorem aux_decl_818 : ∃ q : S.R × S.Fˣ, aux_sym_10576 1 (ev · q.1) ∧ q.1.1 * C q.2.1 = .X := by
  obtain ⟨-, -, -, y, h, aux_sym_3129, r, -⟩ := S.aux_sym_344
  exact ⟨((r.pow 1).aux_sym_176, (Units.mk0 y aux_sym_3129)⁻¹), aux_sym_92.2 ⟨_, _, r.pow 1, rfl⟩, by simp [aux_sym_3410.aux_sym_176, monomial_mul_C, aux_sym_3129]; rfl⟩
def T : aux_sym_6157 where
  X := S.X
  R := S.R
  aux_sym_2804 := S.aux_sym_2804
  ev := ev
  aux_sym_8744 f := ⟨_, _, fun i => aux_sym_92.2 ⟨_, _, coeff_lem_34 f i, rfl⟩, aux_eq_lem_2432 f⟩
  ind := aux_sym_294
  Ω := S.Ω
  aux_sym_4111 := S.aux_sym_4111
  F := S.F
  φ := S.e.comp C
  aux_sym_1453 := S.aux_sym_1453
  G := a.G
  aux_sym_1126 _ _ _ := Prod.ext (mul_div_assoc _ _ _) rfl
  ρ := S.aux_sym_1450
  aux_sym_2867 := S.aux_sym_2867
  Op := a.Op
  up := a.up
  aux_sym_10587 := S.aux_sym_10587
  n := a.n
  k := k
  kpos := S.aux_sym_344.1
  d := S.aux_decl_33.choose
  ν := S.aux_decl_818.choose.1
  aux_sym_5277 := ⟨fun z => X_ne_zero (S.aux_decl_818.choose_spec.2.symm.trans (by rw [z]; exact zero_mul _)), S.aux_decl_818.choose_spec.1⟩
  h := S.aux_decl_818.choose.2
theorem aux_sym_10069 (y : Fin a.n → S.F) : S.T.aux_sym_10069 y = S.e (monomial 1 (S.aux_decl_179 y ^ k)) := by
  show S.e S.aux_decl_818.choose.1.1 * S.e (C (S.aux_decl_818.choose.2.1 * (Matrix.of fun p b => S.aux_decl_33.choose p (y b)).det ^ k)) = _
  rw [← map_mul, C_mul, ← mul_assoc, S.aux_decl_818.choose_spec.2, mul_comm, C_mul_X_eq_monomial]
  simp only [S.aux_decl_33.choose_spec, aux_decl_179]
theorem aux_sym_493 {σ : ℂ ≃+* ℂ} {Φ : S.R ≃+* S.R} (h : ∀ P, (Φ P).1 = aux_sym_8248 π P.1)
    (c : ∀ c : aux_sym_4014, ∃ c' : aux_sym_4014, c'.1 = σ c ∧ π (algebraMap aux_sym_4014 _ c) = algebraMap aux_sym_4014 _ c') : S.T.AuxNs6449 σ Φ := by
  have := S.aux_sym_4111
  have q : ∀ P, IsFractionRing.ringEquivOfRingEquiv Φ (S.e P) = S.e (aux_sym_8248 π P) := fun P => by
    obtain ⟨g, aux_sym_6713, u⟩ := ne_zero_of_poly_lem_30 P
    have i : ∀ f : S.R, IsFractionRing.ringEquivOfRingEquiv Φ (S.e f) = S.e (aux_sym_8248 π f) := fun f =>
      (IsFractionRing.ringEquivOfRingEquiv_algebraMap Φ f).trans (congrArg S.e (h f))
    have := i ⟨_, u⟩
    rw [map_mul, map_mul, map_mul, map_mul, ← i] at this
    exact mul_right_cancel₀ ((_root_.map_ne_zero _).2 (S.aux_ne_zero_lem_626 aux_sym_6713)) this
  refine ⟨fun b y => (c b).elim fun b' u => ((congrArg (ev y) (Subtype.ext ((h _).trans ((aux_eq_lem_9971 b).trans
    (congrArg C u.2))))).trans ((ev y).commutes b')).trans u.1, fun j (f : S.R) u => ?_, fun (y y' : Fin a.n → S.F) u => ?_⟩
  · obtain ⟨x, -, -, u⟩ := aux_sym_92.1 u
    have e := (h f).trans ((congrArg _ u).trans (eq_of_ring_hom_lem_139 _ _ _ _))
    exact aux_sym_92.2 ⟨_, _, coeff_lem_34 (Φ f) j, e.trans (congrArg _ ((congrArg (·.coeff j) e).trans (coeff_monomial_same _ _)).symm)⟩
  obtain rfl : y' = fun b => π (y b) := funext fun b => (S.e.comp C).injective ((u b).trans ((q _).trans
    (congrArg S.e ((eq_of_ring_hom_lem_139 _ _ _ 0).trans (by simp)))))
  refine (S.aux_sym_10069 _).trans (Eq.trans ?_ ((congrArg _ (S.aux_sym_10069 y)).trans (q _)).symm)
  rw [eq_of_ring_hom_lem_139, eq_of_ring_hom_lem_212, mul_pow, map_pow, pow_one, mul_comm]
end aux_sym_7370

end aux_sym_6671.aux_sym_67.W

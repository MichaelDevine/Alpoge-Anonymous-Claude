import Proofs.Derivation.DerivationMvpolyMatrix80
import Proofs.Derivation.DerivationMatrixSubmodule4
import Proofs.Valuation.ValuationMvpolyMatrix8

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs2628.N
open Matrix aux_sym_6671.aux_sym_4504 aux_sym_6671.aux_sym_4504.aux_sym_6424 aux_sym_6671.aux_sym_4504.K aux_sym_6671.aux_sym_4504.A aux_sym_6671.aux_sym_4504.aux_sym_10933
open AuxNs6498 (aux_sym_360 AuxStruct121 aux_sym_10430 aux_sym_79 aux_decl_38 Over)

section
variable {p : ℕ} {R V : Type} [CommRing R] [CommRing V] {X : Set (R →+* V)} {f g : R}
variable (p X) in
def aux_sym_10647 : Prop := ∀ f, ¬ (p : R) ∣ f → ∃ x ∈ X, IsUnit (x f)
theorem aux_sym_10647.aux_decl_367 (h : aux_sym_10647 p X) (q : Prime (p : R)) (n : ¬ (p : R) ∣ g) : aux_sym_10647 p {x ∈ X | IsUnit (x g)} := fun f c =>
  (h (f * g) fun d => (q.dvd_or_dvd d).elim c n).imp fun x u =>
    have := IsUnit.mul_iff.1 (map_mul x f g ▸ u.2); ⟨⟨u.1, this.2⟩, this.1⟩
variable (h : aux_sym_10647 p X) (r : IsRegular (p : V)) (n : ¬ IsUnit (p : V))
include h r n
theorem aux_sym_10647.aux_sym_148 (k : ℕ) (e : ∀ x ∈ X, (p : V) ^ k ∣ x f) : (p : R) ^ k ∣ f := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    obtain ⟨g, rfl⟩ : (p : R) ∣ f := by_contra fun c => (h f c).elim fun x u =>
      n (isUnit_of_dvd_unit ((dvd_pow_self _ k.succ_ne_zero).trans (e x u.1)) u.2)
    rw [pow_succ']
    refine mul_dvd_mul_left _ (ih fun x u => ?_)
    obtain ⟨z, t⟩ := e x u
    rw [map_mul, map_natCast, pow_succ', mul_assoc] at t
    exact ⟨z, r.left t⟩
theorem aux_sym_10647.eq (c : AuxNs4262 p R) (e : ∀ x ∈ X, x f = x g) : f = g := sub_eq_zero.1 (aux_lem_465 c.2 fun k => by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact h.aux_sym_148 r n k fun x u => by rw [map_sub, e x u, sub_self]; exact dvd_zero _)
end

def aux_sym_2926 {Q} (h : auxDef_4276 Q) (s : AuxStruct242) : ℕ := @Nat.find _ (Classical.decPred _) (h _ _ s.H s.hH.1)
theorem aux_lem_24813 {P : ℕ → Prop} {b : ℕ} (h : ∃ c, P c) (k : ∃ c ≤ b, P c) : @Nat.find _ (Classical.decPred _) h ≤ b :=
  let ⟨_, l, k⟩ := k; (@Nat.find_min' _ (Classical.decPred _) h _ k).trans l
theorem use {Q} (h : auxDef_4276 Q) {s : AuxStruct242} {p : ℕ} [Fact p.Prime] (l : aux_sym_2926 h s < p) : Q p s.H s.μ ⊤ (aux_sym_2926 h s) :=
  (@Nat.find_spec _ (Classical.decPred _) (h _ _ s.H s.hH.1)).2 ⊤ p _ Fact.out l (aux_sym_10933.aux_sym_6537 s)

structure AuxStruct23 {D : AuxStruct54} (C : D.AuxNs171) (p : ℕ) [Fact p.Prime] extends AuxStruct242 where
  v : aux_sym_360 p
  c : aux_sym_3583 D.n ℝ
  𝔱 : aux_sym_5898 D.n
  δ : aux_sym_5046 D.n ℚ
  (r m N : ℕ)
  K₁ : IntermediateField ℚ ℂ
  𝒢 : Set (AuxNs6498.DerivationMatrixDetStruct C s K₁ N)
  𝒜 : ∀ M, Set (AuxStruct121 v C s M)
  F : AuxNs6498.AuxStruct38 v C s H 𝒜 𝒢 r m c 𝔱
  aux_sym_1175 : r.Coprime p
  aux_sym_9828 : AuxNs6498.AuxStruct11 v C r m c 𝔱 δ
  pad : AuxNs4262 p v.V
  σ : ℂ ≃+* ℂ
  σ' : v.V →+* v.V
  aux_sym_484 : v.auxDef_8896 σ ∧ ∀ x, (σ' x : ℂ) = σ x
  a₀ : AuxStruct121 v C s 3
  x₀ : a₀.R →+* v.V
  E₀ : Matrix (Fin s.N) (Fin D.n) ℂ
  fld_190 : a₀ ∈ 𝒜 3 ∧ a₀.aux_sym_7508 x₀ c E₀
  G₀ : aux_sym_5046 s.N v.V
  K : AuxStruct224 p H μ ⊤
  aux_sym_2804 : aux_sym_6522.idealRingHomPrimeDef_3
  mor : aux_sym_6522.detIdealLocalRingDef_2
  can : aux_sym_6522.auxDef_11640
  lt : aux_sym_2926 aux_sym_6522.aux_sym_304 toAuxStruct242 < p ∧ aux_sym_2926 mor toAuxStruct242 < p ∧ aux_sym_2926 can toAuxStruct242 < p
variable {D : AuxStruct54} {C : D.AuxNs171} {p : ℕ} [Fact p.Prime] {e : AuxStruct23 C p} {M M' d d' : ℕ} {a : AuxStruct121 e.v C e.s M} {b : AuxStruct121 e.v C e.s M'}
  {η : b.R →+* a.R} {g : GL (Fin e.s.N) a.R} {α β : aux_sym_5046 D.n ℚ} {x : a.R →+* e.v.V} {k : aux_sym_5046 e.s.N e.v.V} {y : aux_sym_3583 D.n ℝ}
  {E E' : Matrix (Fin e.s.N) (Fin D.n) ℂ} {φ : a.R →+* a.R} {G : aux_sym_5046 e.s.N a.R}
variable (e) in
abbrev aux_sym_3836 : aux_sym_5046 e.s.N e.v.V →+* aux_sym_5046 e.s.N ℂ := e.v.V.subtype.mapMatrix
theorem aux_lem_21111 : Function.Injective (aux_sym_3836 e) := Matrix.map_injective Subtype.val_injective
theorem aux_sym_344 {z : e.v.V} : ¬ IsUnit z ↔ e.v.V.valuation z < 1 := (e.v.V.valuation_lt_one_iff z)
theorem aux_sym_10535 : ¬ IsUnit (p : e.v.V) := aux_sym_344.2 e.v.lt
variable (a φ G) in
def aux_sym_78 : AuxStruct76 e.s.N e.s.m a.R := ⟨a.t, a.d, a.A, φ, G⟩
theorem aux_sym_5923 (m : a ∈ e.𝒜 M) : aux_sym_6522.aux_sym_7723 p a.t := ⟨⟨a.aux_sym_6746, a.aux_sym_7045⟩, (e.F.dom M a m).1, a.aux_sym_4369⟩
theorem aux_sym_9431 (m : a ∈ e.𝒜 M) : Prime (p : a.R) := (e.aux_sym_2804 p _ _ _ Fact.out (aux_sym_5923 m)).1
theorem aux_sym_3139 (m : a ∈ e.𝒜 M) : aux_sym_6522.AuxNs4585 p e.H ⊤ (aux_sym_78 a φ G) :=
  ⟨⟨a.aux_sym_6746, a.aux_sym_7045⟩, (e.aux_sym_2804 p _ _ _ Fact.out (aux_sym_5923 m)).2.2.2.1, a.dt, fun _ _ _ => trivial, e.hH.2.1 ▸ a.aux_sym_7285⟩
theorem aux_sym_1211 : aux_sym_6522.aux_sym_9807 e.H e.μ ⊤ (aux_sym_78 a φ G) := ⟨e.s.low.trans (Equiv.subtypeEquivRight fun i => by
  have := e.hH.2.2 i
  rw [Fin.ext_iff, and_iff_left (AddSubgroup.mem_top _)]
  change _ = 0 ↔ _
  omega), a.aux_sym_1211⟩
theorem aux_lem_15846 (m : a ∈ e.𝒜 M) (l : Lift p φ) (w : aux_sym_1456 p e.H e.μ ⊤ G)
    (f : ∀ i, derivationRingHomSumDef e.H (aux_sym_78 a φ G) (aux_sym_78 a φ G) (a.d i) (.id _) φ G) : (aux_sym_78 a φ G).AuxNs149 p e.H e.μ ⊤ :=
  have o := aux_sym_3139 (φ := φ) (G := G) m
  ⟨⟨o.1, l⟩, o.2, o.3, o.4, o.5, aux_sym_1211, fun i => by simpa [derivationRingHomSumDef, aux_sym_78, a.dt] using f i, w⟩
theorem aux_lem_5231 {R : Type} [CommRing R] {G : aux_sym_5046 e.s.N R} : AuxNs6498.AuxNs6441 G ↔ AuxNs6441 e.H e.μ G := forall₂_congr fun i j => by
  have := e.hH.2.2 i; have := e.hH.2.2 j
  exact imp_congr_left (by rw [Fin.lt_def]; omega)
theorem aux_eq_lem_6482 (R : Type) [CommRing R] : diagonal (fun c => (p : R) ^ (2 - e.s.w c : ℕ)) = aux_sym_2935 p e.H e.μ R :=
  congrArg diagonal (funext fun i => congrArg _ (by have := e.hH.2.2 i; omega))
theorem aux_sym_2187 (m : a ∈ e.𝒜 M) : 3 ∣ M := let ⟨⟨k, h, _⟩, _⟩ := e.F.aux_sym_5807 M a m; ⟨k, h⟩
theorem aux_lem_361 (m : a ∈ e.𝒜 M) (h : a.aux_sym_7508 x y E) (h' : a.aux_sym_7508 x y E') : E = E' := by
  obtain ⟨γ, g, u, rfl⟩ := ((a.fr _ _ _ h).2.2 _ _).1 h'
  have : γ.1 = 1 := Matrix.ext fun i j => sub_eq_zero.1 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ((aux_iff_lem_611.1
    (((e.aux_sym_9828.aux_sym_8097 (p * ((γ.1 - 1) i j).natAbs + 1) 0 (by simp)).1 y y (aux_lem_31002 (aux_lem_8419 h))).2 γ (aux_sym_10111 (aux_sym_2187 m) g)
      (u ▸ aux_lem_31002 (aux_lem_8419 h))).1).2 i j) (by
    have := Nat.le_mul_of_pos_left ((γ.1 - 1) i j).natAbs (Fact.out : p.Prime).pos
    rw [Int.natAbs_natCast, ← Matrix.sub_apply]; omega))
  rw [this, Matrix.map_one _ Int.cast_zero Int.cast_one, Matrix.mul_one]
theorem aux_sym_7136 (m : a ∈ e.𝒜 M) (o : Over a b η g α) (h : a.aux_sym_7508 x y E) :
    ∃ E', b.aux_sym_7508 (x.comp η) (aux_sym_79 α y) E' ∧ E' * aux_decl_38 α = aux_sym_3836 e (g.1.map x) * E := by
  obtain ⟨F₀, F', u, u', w⟩ := o.2.2.2 x y E h
  rw [aux_lem_361 m u h, Nat.cast_one, one_smul] at w
  exact ⟨F', u', w⟩
theorem aux_sym_1626 (m : a ∈ e.𝒜 M) (o : Over a b η 1 1) (h : a.aux_sym_7508 x y E) : b.aux_sym_7508 (x.comp η) y E := by
  obtain ⟨F, u, w⟩ := aux_sym_7136 m o h
  rw [aux_eq_lem_8533, Matrix.mul_one, Units.val_one, Matrix.map_one _ (map_zero x) (map_one x), map_one, Matrix.one_mul] at w
  rwa [aux_lem_7875, w] at u
theorem aux_sym_1372 (o : Over a b η g α) : auxDef_3608 e.H ⊤ g.1 ∧ AuxNs6441 e.H e.μ g.1 ∧
    ∀ i, derivationRingHomSumDef e.H (aux_sym_78 a (.id _) 0) (aux_sym_78 b (.id _) 0) (a.d i) (RingHom.id _) η g.1 :=
  ⟨⟨⟨g.isUnit, fun x => e.hH.2.1 ▸ (one_smul _ _).symm.trans (o.2.2.1 x)⟩, fun _ _ _ => trivial⟩, aux_lem_5231.1 o.2.1, fun i => by
    have : (∑ j, a.d i (a.t j) • fun c => a.A j c) = a.A i := by simp [a.dt]
    have q := o.1 i
    rw [← this, ← e.hH.2.1] at q
    exact q⟩

variable (a x) in
def auxDef_13345 (α : aux_sym_5046 D.n ℚ) (k : aux_sym_5046 e.s.N e.v.V) : Prop := ∃ E, a.aux_sym_7508 x (aux_sym_79 α e.c) E ∧ E * aux_decl_38 α = aux_sym_3836 e k * e.E₀
variable (a x k) in
def AuxNs231 : Prop := ∃ d α, Nat.Coprime d p ∧ aux_sym_10430 D D d α ∧ auxDef_13345 a x α k
theorem aux_sym_8446 (m : a ∈ e.𝒜 M) (m' : b ∈ e.𝒜 M') (o : Over a b η g β) (h : a.aux_sym_7508 x (aux_sym_79 α e.c) E) :
    auxDef_13345 a x α k ↔ auxDef_13345 b (x.comp η) (β * α) (g.1.map x * k) := by
  obtain ⟨F, u, w⟩ := aux_sym_7136 m o h
  rw [← aux_lem_12298] at u
  refine ⟨fun ⟨_, t, s⟩ => ⟨F, u, ?_⟩, fun ⟨_, t, s⟩ => ⟨E, h, ?_⟩⟩
  · rw [aux_eq_lem_12289, ← Matrix.mul_assoc, w, aux_lem_361 m h t, Matrix.mul_assoc, s, map_mul, Matrix.mul_assoc]
  · rw [aux_lem_361 m' t u, aux_eq_lem_12289, ← Matrix.mul_assoc, w, map_mul, Matrix.mul_assoc, Matrix.mul_assoc] at s
    obtain ⟨z, q⟩ := ((g.isUnit.map x.mapMatrix).map (aux_sym_3836 e)).exists_left_inv
    have q : z * aux_sym_3836 e (g.1.map x) = 1 := q
    rw [← Matrix.one_mul (E * _), ← q, Matrix.mul_assoc, s, ← Matrix.mul_assoc, q, Matrix.one_mul]
theorem AuxNs231.map (h : AuxNs231 a x k) (m : a ∈ e.𝒜 M) (m' : b ∈ e.𝒜 M') (c : d.Coprime p) (u : aux_sym_10430 D D d β) (o : Over a b η g β) :
    AuxNs231 b (x.comp η) (g.1.map x * k) :=
  let ⟨_, _, c', u', E, t⟩ := h; ⟨_, _, c.mul_left c', aux_lem_5129 u u', (aux_sym_8446 m m' o t.1).1 ⟨E, t⟩⟩
variable (e) in
def AuxNs262 (P : ∀ {M} (a : AuxStruct121 e.v C e.s M), (a.R →+* e.v.V) → aux_sym_5046 e.s.N e.v.V → Prop) : Prop := ∀ M M', ∀ a ∈ e.𝒜 M, ∀ b ∈ e.𝒜 M',
  ∀ η g d α, Nat.Coprime d p → aux_sym_10430 D D d α → Over a b η g α → ∀ x k, AuxNs231 a x k → (P a x k ↔ P b (x.comp η) (g.1.map x * k))
variable {P : ∀ {M} (a : AuxStruct121 e.v C e.s M), (a.R →+* e.v.V) → aux_sym_5046 e.s.N e.v.V → Prop}
theorem aux_sym_302 (i : AuxNs262 e P) {Q : Prop} (m : a ∈ e.𝒜 M) (m' : b ∈ e.𝒜 M') (c : d.Coprime p) (u : aux_sym_10430 D D d β) (o : Over a b η g β)
    (u' : aux_sym_10430 D D d α) (h : a.aux_sym_7508 x (aux_sym_79 α e.c) E) :
    (∃ k, auxDef_13345 a x α k ∧ (P a x k ↔ Q)) ↔ ∃ k, auxDef_13345 b (x.comp η) (β * α) k ∧ (P b (x.comp η) k ↔ Q) := by
  have t := fun k s => i _ _ a m b m' η g d β c u o x k ⟨d, α, c, u', s⟩
  refine ⟨fun ⟨k, s, q⟩ => ⟨_, (aux_sym_8446 m m' o h).1 s, (t k s).symm.trans q⟩, fun ⟨k, s, q⟩ => ?_⟩
  obtain ⟨z, w⟩ := (g.isUnit.map x.mapMatrix).exists_right_inv
  rw [← one_mul k, ← w, mul_assoc] at s q
  exact ⟨_, (aux_sym_8446 m m' o h).2 s, (t _ ((aux_sym_8446 m m' o h).2 s)).trans q⟩
theorem aux_sym_6185 (i : AuxNs262 e P) (m : a ∈ e.𝒜 M) (c : d.Coprime p) (u : aux_sym_10430 D D d α) (h : a.aux_sym_7508 x (aux_sym_79 α e.c) E) :
    ∃ k, auxDef_13345 a x α k ∧ (P a x k ↔ P e.a₀ e.x₀ 1) := by
  obtain ⟨-, b, aux_sym_9404, j, s⟩ := e.F.aux_sym_5807 M a m
  have X := (aux_lem_8419 e.fld_190.2).choose_spec.1
  have u1 : aux_sym_10430 D D d 1 := aux_lem_3587 u.1
  have h_step_41578 := (aux_lem_7875 e.c).symm ▸ e.fld_190.2
  obtain ⟨e₁, m₁, x₁, η₁, g₁, ⟨E₁, o₁⟩, q₁, v₁⟩ := e.F.aux_sym_6318 1 d α e.c b aux_sym_9404 _ _ (Nat.coprime_one_left p) c u X (aux_sym_1626 m s.2 h)
  obtain ⟨e₂, m₂, x₂, η₂, g₂, ⟨E₂, o₂⟩, q₂, v₂⟩ := e.F.aux_sym_6318 1 d 1 e.c e.a₀ e.fld_190.1 _ _ (Nat.coprime_one_left p) c u1 X h_step_41578
  obtain ⟨e₃, m₃, ξ₁, ξ₂, f₁, f₂, x₃, w₁, w₂, rfl, rfl, E₃, aux_sym_2174⟩ := e.F.meet _ e₁ m₁ e₂ m₂ _ _ _ _ _ o₁ o₂
  rw [← aux_lem_7875 e.c] at o₁ o₂ aux_sym_2174
  rw [aux_sym_302 i m aux_sym_9404 c u1 s.2 u h, ← q₁, one_mul, ← mul_one α, ← aux_sym_302 i m₁ aux_sym_9404 c u v₁ u1 o₁, ← mul_one (1 : aux_sym_5046 D.n ℚ),
    ← aux_sym_302 i m₃ m₁ c u1 w₁ u1 aux_sym_2174, aux_sym_302 i m₃ m₂ c u1 w₂ u1 aux_sym_2174, mul_one (1 : aux_sym_5046 D.n ℚ), aux_sym_302 i m₂ e.fld_190.1 c u1 v₂ u1 o₂, q₂, mul_one]
  exact ⟨1, ⟨_, h_step_41578, by rw [aux_eq_lem_8533, map_one, Matrix.mul_one, Matrix.one_mul]⟩, Iff.rfl⟩
theorem aux_iff_lem_1462 (i : AuxNs262 e P) (m : a ∈ e.𝒜 M) (h : AuxNs231 a x k) : P a x k ↔ P e.a₀ e.x₀ 1 := by
  obtain ⟨d, α, c, u, E, t, s⟩ := h
  obtain ⟨k', ⟨E', t', s'⟩, q⟩ := aux_sym_6185 i m c u t
  rwa [aux_lem_21111 (eq_of_complex_lem_511 e.fld_190.2 (s.symm.trans (aux_lem_361 m t t' ▸ s')))]
theorem aux_sym_8822 (m : a ∈ e.𝒜 M) (c : d.Coprime p) (u : aux_sym_10430 D D d α) (h : a.aux_sym_7508 x (aux_sym_79 α e.c) E) : ∃ k, auxDef_13345 a x α k :=
  (aux_sym_6185 (P := fun _ _ _ => True) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => Iff.rfl) m c u h).imp fun _ => And.left
theorem AuxNs231.aux_decl_416 (h : AuxNs231 a x k) (m : a ∈ e.𝒜 M) : auxDef_3608 e.H ⊤ k ∧ AuxNs6441 e.H e.μ k :=
  (aux_iff_lem_1462 (P := fun _ _ k => auxDef_3608 e.H ⊤ k ∧ AuxNs6441 e.H e.μ k) (fun _ _ _ _ _ _ _ g _ _ _ _ o x k _ => by
    have u := of_ring_hom_lem_48 (aux_sym_1372 o).1 x
    have f := aux_decl_667 (aux_sym_1372 o).2.1 x
    refine ⟨fun t => ⟨aux_lem_31527 u t.1, aux_sym_3805 f t.2⟩, fun t => ?_⟩
    rw [← nonsing_inv_mul_cancel_left _ k (det_lem_27 u)]
    exact ⟨aux_lem_31527 (aux_lem_28887 u) t.1, aux_sym_3805 (aux_lem_100 f (det_lem_27 u)) t.2⟩) m h).2 ⟨aux_lem_28096, aux_lem_30365⟩
theorem aux_lem_3078 (h : y ∈ D.X) (c) : y ∈ D.aux_sym_179 ⊤ c := ⟨h, by
  rw [pi_eq_sum_univ' (y - c)]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨Pi.single i 1, trivial, funext fun j => by
    simp [aux_sym_8218, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ)]⟩)⟩
theorem den (m : a ∈ e.𝒜 M) : aux_sym_10647 p {x | ∃ k, AuxNs231 a x k} := fun f n => by
  obtain ⟨⟨M, rfl, c⟩, -⟩ := e.F.aux_sym_5807 M a m
  obtain ⟨b, aux_sym_9404, η, l⟩ := e.F.loc _ a m f n
  obtain ⟨x, y, E, o⟩ := (e.F.dom _ b aux_sym_9404).2
  obtain ⟨α, x', E', ⟨⟨j, u⟩, -⟩, o', t⟩ := e.F.fld_1698 M c a m ⊤ (.inl rfl) _ y (aux_lem_3078 (aux_lem_8419 o).choose_spec.1 _) E 1 1 (fun _ => f)
    (aux_sym_1626 aux_sym_9404 l.1.2 o) (by simpa using l.2.1.map x)
  exact ⟨x', (aux_sym_8822 m (e.aux_sym_1175.pow_left j) u o').imp fun _ s => ⟨_, _, e.aux_sym_1175.pow_left j, u, s⟩, by simpa using t⟩

end aux_sym_6671.AuxNs2628.N

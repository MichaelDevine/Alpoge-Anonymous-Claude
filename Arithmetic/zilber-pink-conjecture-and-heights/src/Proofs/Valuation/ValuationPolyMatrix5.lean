import Proofs.Matrix.MatrixDetIdeal11

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs2628.N
open Matrix aux_sym_6671.aux_sym_4504 aux_sym_6671.aux_sym_4504.aux_sym_6424 aux_sym_6671.aux_sym_4504.K aux_sym_6671.aux_sym_4504.A aux_sym_6671.aux_sym_4504.aux_sym_10933
open AuxNs6498 (aux_sym_360 AuxStruct121 aux_sym_10430 aux_sym_79 aux_decl_38 aux_sym_3395 Over aux_sym_7859 AuxStruct9)
variable {D : AuxStruct54} {C : D.AuxNs171} {p : ℕ} [Fact p.Prime] {e : AuxStruct23 C p} {d : ℕ} {a b : AuxStruct121 e.v C e.s 3} {α β : aux_sym_5046 D.n ℚ}
  {x ψ : a.R →+* e.v.V} {k : aux_sym_5046 e.s.N e.v.V} {y y' : aux_sym_3583 D.n ℝ} {E E' : Matrix (Fin e.s.N) (Fin D.n) ℂ} {i : Fin (C.r 3)}
  {f : Fin (C.r 3) → a.R} {B : Type} [CommRing B] {ι : a.R →+* B} {aux_sym_7508 : (B →+* e.v.V) → aux_sym_3583 D.n ℝ → aux_sym_5046 D.n ℚ → Prop}
  {g : Fin (C.r 3) → B} {κ ε : ℕ} {x' : B →+* e.v.V}

variable (e) in
def aux_sym_7103 : Set (aux_sym_5046 D.n ℚ) := {β | ∃ γ ∈ D.aux_sym_5807 3, ∃ γ' ∈ D.aux_sym_5807 3, β = aux_sym_3395 γ'.1 * (e.δ * aux_sym_3395 γ.1)}
variable (a x y k β) in
def aux_sym_10149 : Prop := β ∈ aux_sym_6570.aux_decl_241 D p 3 e.δ ∧ ∃ E E', a.aux_sym_7508 x y E ∧ a.aux_sym_7508 (e.σ'.comp x) (aux_sym_79 β y) E' ∧
  (p : ℂ) • (E' * aux_decl_38 β) = aux_sym_3836 e (k.map e.σ' * e.G₀ * k⁻¹) * E
variable (e y) in
def aux_sym_4540 : Prop := ∃ γ ∈ D.aux_sym_5807 3, ∀ β ∈ aux_sym_6570.aux_decl_241 D p 3 e.δ, aux_sym_6570.auxDef_8896 e.v C y (aux_sym_79 β y) → ∃ γ' ∈ D.aux_sym_5807 3, β = aux_sym_3395 γ'.1 * (e.δ * aux_sym_3395 γ.1)
variable (e) in
structure AuxStruct249 : Prop where
  ext : ∃ h : aux_sym_6522.auxDef_10730, aux_sym_2926 h e.toAuxStruct242 < p
  sec : aux_sym_6522.auxDef_4329
  aux_sym_5912 : detIdealLocalRingDef
  aux_sym_10809 : detIdealSubringDef
  aux_sym_1032 : ∀ a ∈ e.𝒜 3, ∀ x d α k, Nat.Coprime d p → aux_sym_10430 D D d α → auxDef_13345 a x α k → ∃ α' β, aux_sym_10430 D D d α' ∧ β * α = α' * e.δ ∧ aux_sym_10369 D β ∧
    aux_sym_10149 a β x k (aux_sym_79 α e.c)
  aux_sym_5846 : IsRegular e.G₀.det ∧ ∃ g, e.G₀ = aux_sym_2935 p e.H e.μ _ * g
  one : ∀ a ∈ e.𝒜 3, ∀ i f, AuxStruct9 a i f → ∃ r, ¬ (p : a.R) ∣ r ∧ ∀ x y E, a.aux_sym_7508 x y E → IsUnit (x r) → aux_sym_4540 e y
  hh : aux_sym_7103 e ⊆ aux_sym_6570.aux_decl_241 D p 3 e.δ
theorem aux_sym_517 (h : y ∈ D.X) : ∃ l, C.θ 3 y l ≠ 0 := Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.1 y h)
theorem aux_sym_187 (aux_sym_3150 : AuxNs6498.AuxNs1361 a ι aux_sym_7508 g κ ε i (aux_sym_7103 e)) (o : aux_sym_7508 x' y β) : ∃ s : ℂ, ∀ l, C.θ 3 (aux_sym_79 β y) l = s * x' (g l) :=
  ⟨_ / p ^ ε, fun l => by
    rw [div_mul_eq_mul_div, mul_comm, aux_sym_3150.2.2.2.2.2.2.1 x' y β o l, mul_div_cancel_left₀]
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)⟩
variable (co : AuxStruct9 a i f)
include co
theorem exists_of_complex_lem_49 (m : a ∈ e.𝒜 3) (X : y ∈ D.X) {s : ℂ} (h : ∀ l, C.θ 3 y l = s * ψ (f l)) : ∃ E, a.aux_sym_7508 ψ y E := by
  obtain ⟨z, F, o⟩ := e.F.all a m ψ
  obtain ⟨⟨X', n, -⟩, t⟩ := co _ _ _ o
  obtain ⟨l, u⟩ := aux_sym_517 (C := C) X
  obtain ⟨γ, c, rfl⟩ := ((C.base 3 three_pos dvd_rfl).1.sep z X' y X).1 ⟨s / C.θ 3 z i,
    div_ne_zero (left_ne_zero_of_mul (h l ▸ u)) n, funext fun j => by rw [h, t, Pi.smul_apply, smul_eq_mul]; ring⟩
  exact ⟨_, aux_lem_27498 c o⟩
theorem aux_lem_2937 (o : a.aux_sym_7508 x y E) (X : y' ∈ D.X) (n : C.θ 3 y' i ≠ 0) (h : ∀ j, ∃ F : e.v.V, C.θ 3 y' j / C.θ 3 y' i = F ∧
    ¬ IsUnit (F - x (f j ^ p))) : aux_sym_6570.auxDef_8896 e.v C y y' := by
  obtain ⟨c, t⟩ := co _ _ _ o
  choose F u w using h
  have z : ∀ j, e.v.V.valuation (C.θ 3 y' j / C.θ 3 y' i - (C.θ 3 y j / C.θ 3 y i) ^ p) < 1 := fun j => by
    simpa [u, t] using aux_sym_344.1 (w j)
  exact ⟨i, c, ⟨X, n, fun j => u j ▸ (F j).2, c.2.2.2.imp fun T s => ⟨s.1, fun j q => by
    have := congrArg (· ^ p) (s.2 j q)
    simp only [← map_pow, one_pow] at this
    exact (Valuation.map_eq_of_sub_lt _ (this ▸ z j)).trans this⟩⟩, z⟩
variable (aux_sym_3150 : AuxNs6498.AuxNs1361 a ι aux_sym_7508 g κ ε i (aux_sym_7103 e))
include aux_sym_3150
theorem aux_sym_138 (o : aux_sym_7508 x' y β) (o' : a.aux_sym_7508 ψ (aux_sym_79 β y) E') : x' (g i) ≠ 0 ∧ ∀ l, x' (g l) = x' (g i) * ψ (f l) := by
  obtain ⟨s, h⟩ := aux_sym_187 aux_sym_3150 o
  obtain ⟨⟨-, n, -⟩, t⟩ := co _ _ _ o'
  rw [h] at n
  have := right_ne_zero_of_mul n
  refine ⟨fun z => this (congrArg _ z), fun l => Subtype.ext ?_⟩
  rw [MulMemClass.coe_mul, t, h, h, mul_div_mul_left _ _ (left_ne_zero_of_mul n), mul_div_cancel₀ _ this]
omit co in
theorem aux_lem_29729 (o : a.aux_sym_7508 (x'.comp ι) y E) : ∃ β ∈ aux_sym_7103 e, aux_sym_7508 x' y β ∧ ∀ γ ∈ D.aux_sym_5807 3, aux_sym_7508 x' y (aux_sym_5088 γ * β) :=
  (aux_sym_3150.2.2.2.2.2.1 x' y E o).imp fun β h => ⟨h.1, (h.2 β).2 ⟨1, one_mem _, ((congrArg (· * β) aux_eq_lem_11171).trans (one_mul β)).symm⟩,
    fun γ c => (h.2 _).2 ⟨γ, c, rfl⟩⟩
theorem aux_decl_187 (t : AuxStruct249 e) (u : aux_sym_4540 e y) (c : aux_sym_10149 a β x k y) :
    β ∈ aux_sym_7103 e ∧ ∀ x', RingHom.comp x' ι = x → (aux_sym_6522.aux_sym_11009 ι g i (f · ^ p) x' ↔ aux_sym_7508 x' y β) := by
  obtain ⟨γ, v, u⟩ := u
  obtain ⟨h, E, E', o, o', -⟩ := c
  obtain ⟨⟨X, n, -⟩, s⟩ := co _ _ _ o'
  have z : ∀ j, ¬ IsUnit (e.σ'.comp x (f j) - x (f j ^ p)) := fun j => aux_sym_344.2 (by simpa [e.aux_sym_484.2] using e.aux_sym_484.1 _ (x (f j)).2)
  obtain ⟨γ₁, v₁, rfl⟩ := u β h (aux_lem_2937 co o X n fun j => ⟨_, (s j).symm, z j⟩)
  refine ⟨⟨γ, v, γ₁, v₁, rfl⟩, ?_⟩
  rintro x' rfl
  refine ⟨fun w => ?_, fun w => (aux_sym_138 co aux_sym_3150 w o').imp_right fun q j => ⟨_, q j, z j⟩⟩
  obtain ⟨β, h₂, o₂, q⟩ := aux_lem_29729 aux_sym_3150 o
  obtain ⟨s, r⟩ := aux_sym_187 aux_sym_3150 o₂
  have X₂ := (t.hh h₂).1.2.1.2 y (aux_lem_8419 o).choose_spec.1
  obtain ⟨l, n₂⟩ := aux_sym_517 (C := C) X₂
  have n₃ : C.θ 3 (aux_sym_79 β y) i ≠ 0 := r i ▸ mul_ne_zero (left_ne_zero_of_mul ((r l ▸ n₂ :) : s * _ ≠ 0)) fun z => w.1 (Subtype.ext z)
  obtain ⟨γ₂, v₂, rfl⟩ := u β (t.hh h₂) (aux_lem_2937 co o X₂ n₃ fun j => (w.2 j).imp fun F c => ⟨by
    rw [div_eq_iff n₃, r, r, c.1, MulMemClass.coe_mul]; ring, c.2⟩)
  have := q _ (mul_mem v₁ (inv_mem v₂))
  rwa [← mul_assoc, ← show aux_sym_5088 _ = _ * aux_sym_3395 _ from aux_lem_23664 _ γ₂, inv_mul_cancel_right] at this
omit co aux_sym_3150

theorem aux_sym_299 {R S : Type} [CommRing R] [CommRing S] [IsDomain R] [IsDomain S] [CharZero S] {η : R →+* S} (j : Function.Injective η)
    {ψ : a.R →+* S} {r} (h : AuxNs6498.ringHomSubringDef_3 a f r) (q : ∀ z ∈ Set.range f ∪ {c | ∀ i, a.d i c = 0}, aux_sym_6522.aux_sym_9507 η (ψ z)) : aux_sym_6522.aux_sym_9507 η (ψ r) := by
  letI := η.toAlgebra
  let F := FractionRing S
  have i := IsFractionRing.injective S F
  have l : Subring.closure ((algebraMap S F).comp ψ '' (Set.range f ∪ {c | ∀ i, a.d i c = 0})) ≤
      (Subalgebra.algebraicClosure R F).toSubring := Subring.closure_le.2 (by
    rintro _ ⟨z, u, rfl⟩
    exact IsAlgebraic.algebraMap (q z u))
  obtain ⟨P, n, w⟩ := h F ((algebraMap S F).comp ψ)
  have u : IsAlgebraic (Subalgebra.algebraicClosure R F) (algebraMap S F (ψ r)) := ⟨P.map (Subring.inclusion l),
    (Polynomial.map_ne_zero_iff (Subring.inclusion_injective l)).2 n, by rw [Polynomial.aeval_def, Polynomial.eval₂_map]; exact w⟩
  have : FaithfulSMul R F := (faithfulSMul_iff_algebraMap_injective R F).2 (i.comp j)
  exact (isAlgebraic_algebraMap_iff i).1 (u.restrictScalars R)
theorem aux_sym_2745 (m : a ∈ e.𝒜 3) {S : Type} [CommRing S] (c : AuxNs4262 p S) {ξ aux_sym_444 : a.R →+* S} (h : AuxNs462 (.span {(p : S)}) ξ aux_sym_444) {z}
    (u : ∀ i, a.d i z = 0) : aux_sym_444 z = ξ z := by
  obtain ⟨v, -, rfl, -⟩ := (aux_sym_3139 (φ := .id _) (G := 0) m).aux_sym_4918 Fact.out (aux_decl_266 (e := e) c) h
  exact (aux_sym_6522.aux_sym_10149.aux_lem_22749 _ _ ξ v (s := ∅) u).trans (add_zero _)
theorem aux_lem_25567 {z : aux_sym_5046 e.s.N e.v.V} (h : L.aux_sym_10576 e.H.L z) (n : z.det ≠ 0) : z.det * z.det = 1 := by
  have n' : (aux_sym_3836 e z).det ≠ 0 := (e.v.V.subtype.map_det z) ▸ fun q => n (Subtype.ext q)
  have := congrArg det (L.aux_sym_10576.aux_sym_9261 (g := aux_sym_3836 e z) (fun v => by
    simpa using aux_eq_lem_801 e.v.V.subtype (c := 1) (fun x => (one_smul _ _).trans (h x)) v) (mul_nonsing_inv _ n'.isUnit))
  rw [det_mul, det_mul, det_transpose, mul_right_comm, ← e.v.V.subtype.map_det, ← map_mul] at this
  exact Subtype.ext ((((e.K.aux_sym_1573 _ _ e.pad.2 (Ideal.mem_span_singleton_self _)).map e.v.V.subtype).k.mul_eq_right).1 this)

variable (a ι aux_sym_7508 g i f) in
def aux_sym_7783 (b : AuxStruct121 e.v C e.s 3) (η : a.R →+* b.R) (φ : b.R →+* b.R) (G : aux_sym_5046 e.s.N b.R) : Prop := ∃ (s : B →+* b.R) (ε n : ℕ)
  (u : Fin n → B) (w : Fin n → aux_sym_5046 e.s.N a.R), s.comp ι = η ∧ (∀ l, s (g l) = s (g i) * φ (η (f l))) ∧
  (∃ v ∈ η.range ⊔ .closure (.range fun l => φ (η (f l))), IsRegular v ∧
    ∀ z, v * s z ∈ η.range ⊔ .closure (.range fun l => φ (η (f l)))) ∧
  (p : b.R) • ∑ k, s (u k) • (w k).map (φ.comp η) = (p : b.R) ^ ε • G ∧ ∀ x' ψ y β E E', aux_sym_7508 x' y β → a.aux_sym_7508 (x'.comp ι) y E →
    a.aux_sym_7508 ψ (aux_sym_79 β y) E' → ((p : ℂ) ^ ε) • (E' * aux_decl_38 β) = aux_sym_3836 e (∑ k, x' (u k) • (w k).map ψ) * E
theorem aux_eq_lem_14515 (t : AuxStruct249 e) (m : a ∈ e.𝒜 3) (co : AuxStruct9 a i f) (aux_sym_3150 : AuxNs6498.AuxNs1361 a ι aux_sym_7508 g κ ε i (aux_sym_7103 e)) (cg : AuxNs6498.derivationIdealRingHomDef_5 a a ι aux_sym_7508 g i f) :
    ∃ b ∈ e.𝒜 3, ∃ h η φ G, ¬ (p : a.R) ∣ h ∧ AuxNs6498.aux_sym_9593 a b h η ∧ aux_sym_7783 a i f ι aux_sym_7508 g b η φ G ∧ (aux_sym_78 b φ G).AuxNs149 p e.H e.μ ⊤ ∧ AuxNs6441 e.H e.μ G ∧
      (∀ x k, AuxNs231 b x k → x.comp φ = e.σ'.comp x ∧ G.map x * k = k.map e.σ' * e.G₀) ∧
      (∀ i, aux_sym_6522.aux_sym_9507 η (φ (b.t i))) ∧ ∀ i j, aux_sym_6522.aux_sym_9507 η (G i j) := by
  have hp : p.Prime := Fact.out
  obtain ⟨r, aux_sym_10648, u1⟩ := t.one a m i f co
  obtain ⟨h₀, e1, e2⟩ := e.F.eta 3 a m i f co
  obtain ⟨J, aux_sym_8643⟩ := t.aux_sym_10809 p _ _ _ _ hp (aux_sym_5923 m) a.dt _ f h₀ e1 e2
  have key : ∀ x k, AuxNs231 a x k → IsUnit (x r) → ∃ y β, aux_sym_10149 a β x k y ∧ β ∈ aux_sym_7103 e ∧
      ∀ x', RingHom.comp x' ι = x → (aux_sym_6522.aux_sym_11009 ι g i (f · ^ p) x' ↔ aux_sym_7508 x' y β) := fun x k ⟨d, α, c, u, o⟩ n =>
    let ⟨_, β, _, _, _, w⟩ := t.aux_sym_1032 a m x d α k c u o; ⟨_, β, w, aux_decl_187 co aux_sym_3150 t (u1 _ _ _ o.choose_spec.1 n) w⟩
  obtain ⟨h, aux_sym_10014, sc⟩ := t.sec p _ _ _ ι g i (f · ^ p) e.v.V _ hp aux_decl_77 (aux_sym_9431 m) e.v.lt aux_sym_3150.1 aux_sym_3150.2.1 aux_sym_3150.2.2.1 (fun x' => by
    obtain ⟨y, E, o⟩ := e.F.all a m (x'.comp ι)
    obtain ⟨β, h, o₂, -⟩ := aux_lem_29729 aux_sym_3150 o
    obtain ⟨s, q⟩ := aux_sym_187 aux_sym_3150 o₂
    exact (aux_sym_517 (C := C) ((t.hh h).1.2.1.2 y (aux_lem_8419 o).choose_spec.1)).imp fun l n z => n ((q l).trans (by rw [z]; exact mul_zero s)))
    ((den m).aux_decl_367 (aux_sym_9431 m) aux_sym_10648) fun x ⟨⟨k, o⟩, n⟩ => by
      obtain ⟨y, β, ⟨-, E, -, w, -⟩, c, q⟩ := key x k o n
      exact (existsUnique_congr fun x' => and_congr_right (q x')).2 (aux_sym_3150.2.2.2.2.1 x y E w β c)
  have aux_sym_1700 := fun d => ((aux_sym_9431 m).dvd_or_dvd d).elim aux_sym_10014 fun d => ((aux_sym_9431 m).dvd_or_dvd d).elim aux_sym_8643 aux_sym_10648
  obtain ⟨b, m', η, lc⟩ := e.F.loc 3 a m _ aux_sym_1700
  have un := lc.2.1
  rw [map_mul, map_mul, IsUnit.mul_iff, IsUnit.mul_iff] at un
  have aux_sym_9054 : ∀ x k, AuxNs231 b x k → AuxNs231 a (x.comp η) k := fun x k ⟨d, α, c, u, E, o, q⟩ => ⟨d, α, c, u, E, aux_sym_1626 m' lc.1.2 o, q⟩
  obtain ⟨s, F, s1, s2, aux_sym_7098, aux_sym_9858⟩ := sc _ η aux_decl_77 un.1 fun z n => (den m' z n).imp fun x u => ⟨⟨u.1.imp (aux_sym_9054 x), un.2.2.map x⟩, u.2⟩
  have := b.aux_sym_7045
  have aux_sym_6695 := Ideal.mem_span_singleton_self (p : b.R)
  obtain ⟨aux_sym_4369, aux_sym_1952⟩ := t.aux_sym_5912 p _ _ _ _ hp (aux_sym_5923 m') b.dt (fun j => η (f (J j))) (by
    convert un.2.1 using 1
    rw [RingHom.map_det]
    exact congrArg det (Matrix.ext fun i j => ((aux_sym_3139 (φ := .id _) (G := 0) m).aux_decl_49 aux_sym_6695 (b.d i) _).trans (by
      simp [aux_sym_78, fun j => (lc.1.1 j).1, b.dt])))
  obtain ⟨φ₁, l₁⟩ := aux_sym_5729 m'
  obtain ⟨φ, ⟨f1, f2⟩, -⟩ := aux_sym_4369 _ _ b.aux_sym_7045 aux_sym_6695 φ₁ (fun j => F (J j)) fun j => by
    have := sub_mem (Ideal.mem_span_singleton.2 (s2 (J j)).2) (l₁ (η (f (J j))))
    rwa [map_pow, sub_sub_sub_cancel_right] at this
  have l : Lift p φ := fun z => sub_add_sub_cancel (φ z) (φ₁ z) _ ▸ add_mem (f1 z) (l₁ z)
  have pt : ∀ x k, AuxNs231 b x k → (x.comp φ = e.σ'.comp x ∧ ∀ l, x (F l) = e.σ' (x (η (f l)))) ∧ x (s (g i)) ≠ 0 ∧
      ∃ y β, aux_sym_10149 a β (x.comp η) k y ∧ aux_sym_7508 (x.comp s) y β := fun x k o => by
    obtain ⟨y, β, c, -, q⟩ := key _ k (aux_sym_9054 x k o) (un.2.2.map x)
    have w := (q (x.comp s) (congrArg x.comp s1)).1 (aux_sym_7098 x ⟨⟨k, aux_sym_9054 x k o⟩, un.2.2.map x⟩)
    obtain ⟨n, z⟩ := aux_sym_138 co aux_sym_3150 w c.2.choose_spec.choose_spec.2.1
    have z' : ∀ l, x (F l) = e.σ' (x (η (f l))) := fun l => mul_left_cancel₀ n
      (((congrArg x (s2 l).1).trans (map_mul x _ _)).symm.trans (z l))
    exact ⟨⟨aux_sym_1952 _ _ _ e.pad.2.toIsHausdorff (aux_sym_3679 l (aux_lem_8257 _)) fun j => (congrArg x (f2 j)).trans (z' _), z'⟩, n, y, β, c, w⟩
  obtain rfl : F = fun l => φ (η (f l)) := funext fun j => (den m').eq e.pad.1 aux_sym_10535 aux_decl_77 fun x ⟨k, o⟩ =>
    ((pt x k o).1.2 j).trans (DFunLike.congr_fun (pt x k o).1.1 _).symm
  obtain ⟨ε', n, u, w, al, c1, c2⟩ := cg
  obtain ⟨aux_sym_10146, aux_sym_10046, aux_sym_4544⟩ := c2 _ s (φ.comp η) b.aux_sym_6746 inferInstance (fun l => (s2 l).1) _ rfl
  set c := ∑ k, s (u k) • (w k).map (φ.comp η) with hc
  obtain ⟨h_step_20628, g₀, q₀⟩ := t.aux_sym_5846
  have aux_sym_1573 := e.K.aux_sym_1573 _ _ e.pad.2 (Ideal.mem_span_singleton_self _)
  have v1 : ∀ x k, AuxNs231 b x k → ((p : b.R) • c).map x = (p : e.v.V) ^ ε' • (k.map e.σ' * e.G₀ * k⁻¹) := fun x k o => by
    obtain ⟨⟨q, -⟩, -, y, β, ⟨-, E, E', o₁, o₂, z⟩, v⟩ := pt x k o
    have := c1 _ _ y β E E' v ((show (x.comp s).comp ι = x.comp η from congrArg x.comp s1).symm ▸ o₁) o₂
    rw [← RingHom.comp_assoc, ← q] at this
    have := (smul_comm _ _ _).trans (congrArg ((p : ℂ) • ·) this)
    simp only [z, ← Matrix.smul_mul] at this
    ext i j
    simpa [c, Matrix.sum_apply] using (congrFun₂ (eq_of_complex_lem_511 o₁ this) i j).symm
  have : ∀ i j, (p : b.R) ^ (ε' + (1 - e.H.wt i ⬝ᵥ e.μ).toNat) ∣ ((p : b.R) • c) i j := fun i j =>
    (den m').aux_sym_148 e.pad.1 aux_sym_10535 _ fun x ⟨k, o⟩ => by
      have := congrFun₂ (v1 x k o) i j
      rw [q₀, ← mul_assoc, aux_sym_1573.aux_eq_lem_3176 (aux_decl_667 (o.aux_decl_416 m').2 _), mul_assoc, mul_assoc, Matrix.smul_apply, aux_sym_2935, diagonal_mul, smul_eq_mul,
        ← mul_assoc, ← pow_add] at this
      exact ⟨_, this⟩
  choose z hz using this
  have v2 : (p : b.R) • c = (p : b.R) ^ ε' • (aux_sym_2935 p e.H e.μ _ * of z) := Matrix.ext fun i j => (hz i j).trans (by
    rw [Matrix.smul_apply, aux_sym_2935, diagonal_mul, smul_eq_mul, pow_add, mul_assoc]; rfl)
  set G := aux_sym_2935 p e.H e.μ _ * of z with hG
  have aux_sym_5381 := b.aux_sym_6746.pow ε'
  have v3 : ∀ x k, AuxNs231 b x k → G.map x * k = k.map e.σ' * e.G₀ := fun x k o => by
    rw [aux_eq_lem_12856 (e.pad.1.pow ε') (Eq.trans (Matrix.ext fun i j => by simp : _ • G.map x = _) (v2 ▸ v1 x k o)),
      nonsing_inv_mul_cancel_right _ _ (det_lem_27 (o.aux_decl_416 m').1)]
  have aux_sym_7392 : L.aux_sym_10576 e.H.L (of z) := aux_lem_15716 (aux_sym_10933.aux_sym_6537 e.toAuxStruct242) b.aux_sym_6746 fun y => aux_eq_lem_12856 aux_sym_5381 (aux_eq_lem_12856 aux_sym_5381 (by
    have : (p : b.R) ^ ε' • (p : b.R) • ((p : b.R) • c * ad e.H.L _ y) = ad e.H.L _ (((p : b.R) • c) *ᵥ y) * (p : b.R) • c := by
      rw [smul_mulVec, L.aux_sym_8511, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, e.hH.2.1, ← aux_sym_10046 y, smul_comm,
        smul_comm _ (p : b.R) (c * _)]
    rwa [v2, smul_mulVec, L.aux_sym_8511, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_comm (p : b.R)] at this))
  have aux_sym_4711 : ∀ (d : aux_sym_10287 b.R) (j : ℕ) (M : aux_sym_5046 e.s.N b.R), ((p : b.R) ^ j • M).map d = (p : b.R) ^ j • M.map d := fun d j M =>
    Matrix.ext fun _ _ => by simp
  obtain ⟨-, aux_sym_3558, -, -, -, h_step_23899⟩ := e.aux_sym_2804 p _ _ _ hp (aux_sym_5923 m)
  have aux_sym_9412 := (h_step_23899 _ η _ ⟨aux_decl_77, lc.2.1, lc.2.2.2.1, fun z => let ⟨r, k, q⟩ := lc.2.2.1 z; ⟨k, r, q⟩⟩).2.1
  have h_step_21256 := (e.aux_sym_2804 p _ _ _ hp (aux_sym_5923 m')).2.1
  obtain ⟨x₁, ⟨k₁, o₁⟩, -⟩ := den m' 1 (aux_sym_9431 m').not_dvd_one
  have := (e.v.V.subtype.comp x₁).charZero
  letI := η.toAlgebra
  have a1 : ∀ z, IsAlgebraic a.R (s z) := fun z => IsIntegral.isAlgebraic (s1 ▸ (aux_sym_3150.1.to_isIntegral z).map s : η.IsIntegralElem _)
  obtain ⟨φ₀, l₀⟩ := aux_sym_5729 m
  have a2 := fun r h => aux_sym_299 (ψ := φ.comp η) (r := r) aux_sym_9412 h (by
    rintro _ (⟨j, rfl⟩ | u)
    · exact IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero (ne_zero_of_map (pt _ _ o₁).2.1)) (a1 (g i))
        ((s2 j).1 ▸ a1 (g j))
    · exact aux_sym_2745 m aux_decl_77 (ideal_of_ring_hom_lem_4 (x := η) l₀ l) u ▸ isAlgebraic_algebraMap _)
  refine ⟨b, m', _, η, φ, G, aux_sym_1700, lc, ⟨s, ε', n, u, w, s1, fun l => (s2 l).1, aux_sym_9858, v2, c1⟩, aux_lem_15846 m' l ⟨of z, ⟨⟨(isUnit_iff_isUnit_det _).2
    (.of_mul_eq_one (of z).det ((den m').eq e.pad.1 aux_sym_10535 aux_decl_77 fun x ⟨k, o⟩ => ?_)), aux_sym_7392⟩, fun _ _ _ => trivial⟩, rfl⟩ fun j => aux_eq_lem_12856 aux_sym_5381 ?_,
    fun i j q => aux_sym_5381.left ((congrFun₂ v2 i j).symm.trans (by simp [aux_lem_5231.1 aux_sym_10146 i j q])), fun x k o => ⟨(pt x k o).1.1, v3 x k o⟩,
    fun j => (lc.1.1 j).1 ▸ a2 _ (al.2 j), fun i j => IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero aux_sym_5381.ne_zero)
      ((isAlgebraic_nat p).pow ε') ?_⟩
  · rw [map_mul, map_one, RingHom.map_det]
    refine aux_lem_25567 (fun v => by simpa using aux_eq_lem_801 x (c := 1) (fun x => (one_smul _ _).trans (aux_sym_7392 x)) v) fun q => ?_
    have := congrArg det (v3 x k o)
    rw [hG, Matrix.map_mul, det_mul, det_mul, det_mul, show det ((of z).map x) = 0 from q, mul_zero, zero_mul] at this
    exact ((det_lem_27 (of_ring_hom_lem_48 (o.aux_decl_416 m').1 e.σ')).isRegular.mul h_step_20628).ne_zero this.symm
  · have := congrArg ((p : b.R) ^ 1 • ·) (aux_sym_4544 (b.d j))
    simp only [smul_add, ← aux_sym_4711, ← smul_mul_assoc _ c, ← mul_smul_comm _ _ c, show ∀ z, s (ι z) = η z from DFunLike.congr_fun s1,
      RingHom.comp_apply, fun j => (lc.1.1 j).1, fun j => (lc.1.1 j).2, ← e.hH.2.1] at this
    rw [pow_one, v2, aux_sym_4711, smul_mul_assoc, mul_smul_comm, ← smul_add] at this
    exact this
  · rw [show _ * G i j = p * c i j from (congrFun₂ v2 i j).symm, hc, Matrix.sum_apply]
    exact (isAlgebraic_nat p).mul ((Subalgebra.algebraicClosure a.R b.R).sum_mem fun k _ => (a1 (u k)).mul (a2 _ (al.1 k i j)))

end aux_sym_6671.AuxNs2628.N

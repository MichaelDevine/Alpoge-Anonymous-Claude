import Proofs.Valuation.ValuationMvpolyPolyMem
import Proofs.Polynomial.PolyMatrixAlgHomEq4
import Proofs.MvPolynomial.MvpolyPolyMatrixEqZero18
import Proofs.Matrix.MatrixDetLinearMapLe6

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_67.B
open Matrix aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157 aux_sym_6671.aux_sym_4702.aux_sym_6157.aux_sym_6412 MvPolynomial aux_sym_6671.aux_sym_7922
open aux_sym_6671.AuxNs6506 (aux_sym_1319 aeval_eq_of_mvpoly_lem_43 aux_sym_7313)
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_sym_3395 aux_decl_38)
open aux_sym_10665.P (aux_sym_10006)
variable {T : aux_sym_6157} {D D' : AuxStruct54} {o : AuxNs895 T D} {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {C : D'.AuxNs171} {m : T.aux_sym_6412} {x x' : T.X} {g : T.G}
  {γ : aux_sym_5527 D'.n} {d M N a : ℕ} {A : Subgroup T.G} {κ : Type}

def aux_sym_8656 (ξ : (Fin (a + 1) → κ) → ℂ) (θ : κ → ℂ) : Prop := ∃ s ≠ 0, ∀ I, ξ I = s * ∏ l, θ (I l)
theorem aux_sym_8656.aux_sym_82 {ξ : (Fin (a + 1) → κ) → ℂ} {θ} (h : aux_sym_8656 ξ θ) (i) : ξ (fun _ => i) ≠ 0 ↔ θ i ≠ 0 := by
  obtain ⟨s, n, e⟩ := h; simp [e, n]
theorem aux_sym_8656.eq {ξ : (Fin (a + 1) → κ) → ℂ} {θ} (h : aux_sym_8656 ξ θ) {i} (n : θ i ≠ 0) (I) : ξ I = ξ (fun _ => i) * ∏ l, θ (I l) / θ i := by
  obtain ⟨s, -, e⟩ := h
  rw [e, e, mul_assoc, ← Finset.prod_mul_distrib]; simp only [mul_div_cancel₀ _ n]
theorem of_complex_prod_lem_2 {e : m.κ ≃ (Fin (a + 1) → κ)} {θ : κ → ℂ} (h : ∃ s : ℂ, ∀ i, T.ev x (m.z i) = s * ∏ j, θ (e i j)) :
    aux_sym_8656 (fun I => T.ev x (m.z (e.symm I))) θ :=
  h.imp fun _ q => ⟨fun z => let ⟨i, n⟩ := m.aux_sym_1398 x; n (by rw [q, z, zero_mul]), fun I => (q _).trans (by rw [e.apply_symm_apply])⟩
theorem aux_mem_lem_2020 (x : T.X) : o.pr x ∈ D.X := o.im.1.le ⟨x, rfl⟩
theorem aux_eq_lem_11813 (h : α * o.mat g = aux_sym_3395 γ.1 * α) (x : T.X) : aux_sym_283 o α (g • x) = aux_sym_47 γ (aux_sym_283 o α x) := (aux_eq_lem_8286 h x).trans (aux_eq_lem_2869 _ _)
theorem eq_zero_of_complex_finset_lem (aux_sym_10256 : F.aux_sym_3740) {ι : Type} (s : Finset ι) (f : ι → aux_sym_3583 D.n ℝ → ℂ) (h : ∀ i, f i ∈ aux_sym_10006 D) (z : ∀ y ∈ D.X, ∏ i ∈ s, f i y = 0) :
    ∃ i, ∀ y ∈ D.X, f i y = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using z _ aux_sym_10665.P.aux_sym_4150
  | insert i s n ih =>
    exact ((aux_sym_2902.AuxNs2664.aux_lem_3078 D.y₀ ▸ (aux_sym_10256 D ⊤ _ (aux_sym_2902.AuxNs2664.aux_lem_1043 aux_sym_10665.P.aux_sym_4150)).2.2.2.2.2.2.2.1) _ _ (h i).1 (prod_mem fun i (_ : i ∈ s) => h i).1
      fun y k => by rw [← z y k, Finset.prod_insert n, Finset.prod_apply]).elim (⟨i, ·⟩) fun q => ih fun y k => by rw [← q y k, Finset.prod_apply]
theorem aux_eq_zero_lem_1563 (aux_sym_1033 : F.auxDef_6035) (hx : AuxStruct23.complexContinuousNormDef_2) {f} (h : f ∈ aux_sym_10006 D) (z : ∀ y, D.aux_sym_3590 y → f y = 0) : ∀ y ∈ D.X, f y = 0 := fun y k =>
  isClosed_singleton.closure_subset_iff.2 (Set.forall_mem_image.2 fun _ q => z _ q.2) (((((hx D).2.1 f h.1).1 y k).mono fun _ q =>
    q.2.1).mem_closure_image ((aux_sym_1033 D).2.2 ⊤ y ⟨k, fun _ _ _ _ => trivial, L.aux_lem_29828⟩))
variable (h : aux_sym_10430 D D' d α)
include h
theorem aux_lem_10371 (x : T.X) : aux_sym_283 o α x ∈ D'.X := h.2.1.2 _ (aux_mem_lem_2020 x)
theorem aux_eq_lem_13662 (o : AuxNs895 T D) {y} (k : y ∈ D'.X) : ∃ x, aux_sym_283 o α x = y := by
  obtain ⟨β, hb, -, b⟩ := aux_eq_lem_13270 h
  exact (o.im.1.ge (hb.2.1.2 y k)).imp fun x q => (congrArg (aux_sym_79 α) q).trans ((aux_lem_12298 α β y).symm.trans (by rw [b, aux_lem_7875]))
theorem aux_eq_lem_15367 (q : aux_sym_283 o α x = aux_sym_283 o α x') : ∃ s : ℂˣ, x' = s • x := by
  obtain ⟨β, -, b, -⟩ := aux_eq_lem_13270 h
  exact (o.im.2 _ _).1 (by simpa only [aux_sym_283, ← aux_lem_12298, b, aux_lem_7875] using congrArg (aux_sym_79 β) q)
theorem lift (o : AuxNs895 T D) (k : γ ∈ D'.aux_sym_5807 M) : ∃ g, α * o.mat g = aux_sym_3395 γ.1 * α := by
  obtain ⟨β, hb, -, b⟩ := aux_eq_lem_13270 h
  exact ((o.inj.2 _).2 (aux_lem_5129 (aux_lem_5129 h (aux_exists_lem_302 k).choose_spec).choose_spec hb)).imp fun g q => by
    rw [q, ← Matrix.mul_assoc, b, Matrix.one_mul]
theorem aux_eq_lem_1675 {γ' : aux_sym_5527 D'.n} (e : aux_sym_3395 γ.1 * α = aux_sym_3395 γ'.1 * α) : γ = γ' := by
  obtain ⟨β, -, -, b⟩ := aux_eq_lem_13270 h
  exact Units.ext (Matrix.map_injective (Int.cast_injective (α := ℚ)) (by simpa only [Matrix.mul_assoc, b, Matrix.mul_one] using congrArg (· * β) e))
theorem aux_mem_lem_319 (p : 0 < N) (l : AuxNs5727 o α N A) : A ∈ T.Op :=
  let ⟨M, a, _, b⟩ := (aux_sym_2902.AuxStruct26.aux_lem_290 D D' α (aux_lem_9989 h)).2 N p
  (o.op A).2 ⟨M, a, fun g γ k q => (l g).2 ((b γ k).imp fun _ s => ⟨s.1, q ▸ s.2.symm⟩)⟩
theorem aux_eq_lem_13436 (p : 0 < M) (t : 3 ∣ M) (is : Is o α C M m) {y} (k : y ∈ D'.X) (r : ∀ i j, C.θ M y i / C.θ M y j ∈ aux_sym_4014) :
    ∃ x, aux_sym_283 o α x = y ∧ m.AuxNs243 aux_sym_4014 x := by
  obtain ⟨x, rfl⟩ := aux_eq_lem_13662 h o k
  obtain ⟨a, e, v, -⟩ := is.aux_sym_7313
  obtain ⟨j, n⟩ := Function.ne_iff.1 ((C.base M p t).1.model.ne _ k)
  have n' := ((of_complex_prod_lem_2 (v x)).aux_sym_82 j).2 n
  refine ⟨(Units.mk0 _ n')⁻¹ • x, aux_sym_2531 _ _, e.symm.surjective.forall.2 fun I => ?_⟩
  rw [aux_sym_4673, (of_complex_prod_lem_2 (v x)).eq n I, Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_cancel_left₀ n']
  exact prod_mem fun k _ => r _ _
theorem linear_map_complex_ne_zero_lem_2 (aux_sym_7180 : auxDef_12483) (m : T.aux_sym_6412) (p : 0 < M) (l : AuxNs5727 o α M A) : ∃ μ : T.X → ℂ, (∀ x, μ x ≠ 0) ∧ ∀ n,
    (∀ f ∈ T.aux_sym_35 A, T.aux_sym_235 n f → ∃ G, D'.AuxStruct153 M (T.k * n) G ∧ ∀ x, T.ev x f = μ x ^ n * G (aux_sym_283 o α x)) ∧ ∀ G, D'.AuxStruct153 M (T.k * n) G →
      ∀ Λ : ℂ →ₗ[aux_sym_4014] aux_sym_4014, ∃ f ∈ T.aux_sym_35 A, T.aux_sym_235 n f ∧ ∀ x, m.AuxNs243 aux_sym_4014 x → T.ev x f = Λ (μ x ^ n * G (aux_sym_283 o α x)) := by
  obtain ⟨β, hb, aux_sym_8407, -⟩ := aux_eq_lem_13270 h
  obtain ⟨j, aux_sym_7167, aux_sym_4350, aux_sym_725, -, aux_sym_5151, h_step_51152, -⟩ := aux_sym_7180 D D' d α h
  obtain ⟨-, -, -, -, -, h_step_48002, -⟩ := aux_sym_7180 D' D d β hb
  obtain ⟨N, p', q⟩ := (o.op A).1 (aux_mem_lem_319 h p l)
  choose τ e using fun x => (o.im.2 _ x).1 (o.sc _ (aux_mem_lem_2020 x)).1
  have ev : ∀ {n f}, T.aux_sym_235 n f → ∀ x, T.ev x f = (τ x).1 ^ n * T.ev (o.sec (o.pr x)) f := fun k x => (congrArg (T.ev · _) (e x)).trans (k _ _)
  have zc : ∀ {n} (γ : aux_sym_5527 n), aux_decl_38 (aux_sym_3395 γ.1) = γ.1.map Int.cast := fun γ => Matrix.ext fun _ _ => Rat.cast_intCast _
  replace h_step_51152 := fun g γ (k : γ ∈ D'.aux_sym_5807 M) => h_step_51152 (o.mat g) (aux_sym_3395 γ.1) (aux_lem_9989 ((o.inj.2 _).1 ⟨g, rfl⟩).choose_spec) (aux_lem_9989 (aux_exists_lem_302 k).choose_spec)
  have mu : ∀ g, ∀ γ ∈ D'.aux_sym_5807 M, α * o.mat g = aux_sym_3395 γ.1 * α → ∀ x, τ x / j (o.pr x) ^ T.k =
      τ (g • x) / j (o.pr (g • x)) ^ T.k * D'.aux_sym_9256 (γ.1.map Int.cast) (aux_sym_283 o α x) ^ T.k := fun g γ k r x => by
    obtain ⟨s, s1, s2⟩ := (o.sc _ (aux_mem_lem_2020 x)).2 g
    have : (τ x)⁻¹ * (τ (g • x) * s) = 1 := aux_sym_1362 (m := m) (x := g • o.sec (o.pr x)) fun i => by
      rw [mul_smul, mul_smul, ← s1, ← o.eqv, ← e, ← T.aux_sym_1126, ← eq_inv_smul_iff.2 (e x).symm]
    rw [inv_mul_eq_one.1 this, Units.val_mul, s2, ← zc, aux_sym_283, eq_div_of_mul_eq (aux_sym_725 _ (aux_mem_lem_2020 x)) (h_step_51152 g γ k r _ (aux_mem_lem_2020 x)), ← o.eqv]
    have := aux_sym_725 _ (aux_mem_lem_2020 (o := o) (g • x))
    rw [div_pow, mul_pow]; field_simp
  have n0 : ∀ x, τ x / j (o.pr x) ^ T.k ≠ 0 := fun x => div_ne_zero (τ x).ne_zero (pow_ne_zero _ (aux_sym_725 _ (aux_mem_lem_2020 x)))
  refine ⟨_, n0, fun n => ⟨fun f k dg => ?_, fun G k Λ => ?_⟩⟩
  · have e : ∀ x, T.ev x f = (τ x / j (o.pr x) ^ T.k) ^ n * (T.ev (o.sec (aux_sym_79 β (aux_sym_283 o α x))) f * j (aux_sym_79 β (aux_sym_283 o α x)) ^ (T.k * n)) := fun x => by
      have := aux_sym_725 _ (aux_mem_lem_2020 (o := o) x)
      rw [aux_sym_283, ← aux_lem_12298, aux_sym_8407, aux_lem_7875, ev dg x, div_pow, pow_mul]; field_simp
    refine ⟨_, ⟨h_step_48002 _ ((aux_sym_10006 D).mul_mem ((o.aux_sym_4243 N n (fun y => T.ev (o.sec y) f) p').2 ⟨1, fun _ => 1, fun _ => f, fun _ =>
      ⟨dg, fun a γ s t => k a (q a γ s t)⟩, by simp⟩).1 ((aux_sym_10006 D).pow_mem aux_sym_7167 (T.k * n))), fun γ s y t => ?_⟩, e⟩
    obtain ⟨x, rfl⟩ := aux_eq_lem_13662 h o t
    obtain ⟨g, r⟩ := lift h o s
    refine mul_left_cancel₀ (pow_ne_zero n (n0 (g • x))) ?_
    rw [← aux_eq_lem_11813 r, ← mul_assoc _ (_ ^ _), pow_mul (D'.aux_sym_9256 _ _), ← mul_pow, ← mu g γ s r]
    exact (e _).symm.trans ((aux_eq_lem_15914 k ((l g).2 ⟨γ, s, r⟩) x).trans (e x))
  · obtain ⟨r, c, g, aux_sym_7635, aux_sym_4725⟩ := (o.aux_sym_4243 N n _ p').1 ⟨(aux_sym_10006 D).mul_mem (aux_sym_5151 G k.1) ((aux_sym_10006 D).pow_mem aux_sym_4350 (T.k * n)), fun γ s y t => by
      obtain ⟨g, r⟩ := (o.inj.2 _).2 (aux_exists_lem_302 s)
      obtain ⟨γ', s', r'⟩ := (l g).1 (q g γ s r)
      obtain ⟨x, rfl⟩ := o.im.1.ge t
      have a := h_step_51152 g γ' s' r' _ t
      have b := k.2 γ' s' _ (aux_lem_10371 (o := o) h x)
      have c := aux_sym_725 _ (aux_mem_lem_2020 (o := o) (g • x))
      rw [← aux_eq_lem_11813 r', ← zc, aux_sym_283, aux_sym_283, eq_div_of_mul_eq (aux_sym_725 _ t) a] at b
      rw [← zc, ← aux_eq_lem_2869, show aux_sym_3395 γ.1 = o.mat g from r.symm, show aux_sym_2902.aux_sym_3395 γ.1 = o.mat g from r.symm]
      simp only [Pi.mul_apply, Pi.pow_apply, Pi.inv_apply, ← o.eqv, b, div_pow, mul_pow, inv_pow]; field_simp⟩
    have e : ∀ x, (τ x / j (o.pr x) ^ T.k) ^ n * G (aux_sym_283 o α x) = ∑ i, c i * T.ev x (g i) := fun x => by
      simp only [fun i => ev (aux_sym_7635 i).1 x, mul_left_comm (c _), ← Finset.mul_sum, ← aux_sym_4725 _ (aux_mem_lem_2020 x), Pi.mul_apply, Pi.pow_apply,
        Pi.inv_apply, aux_sym_283, pow_mul]; ring
    refine ⟨_, sum_mem_of_linear_map_complex_lem e (fun a s x => ?_) Λ, sum_lem_142 _ fun i => (aux_sym_7635 i).1, fun x t => ?_⟩
    · obtain ⟨γ, s, r⟩ := (l a).1 s
      rw [aux_eq_lem_11813 r, k.2 γ s _ (aux_lem_10371 h x), mu a γ s r x, mul_pow, pow_mul, mul_assoc]
    · rw [e, map_sum, map_sum, AddSubmonoidClass.coe_finset_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, mul_comm (c i)]
      exact (mul_comm _ _).trans (congrArg Subtype.val (Λ.map_smul ⟨_, mem_algebraicClosure_iff.2 (aux_lem_29301 t (g i))⟩ (c i))).symm
omit h
theorem aux_lem_112 (aux_sym_1524 : aux_sym_9078.F.ringHomSubfieldComplexDef_3) (aux_sym_10256 : F.aux_sym_3740) (aux_sym_1033 : F.auxDef_6035) (aux_sym_9575 : F.AuxNs4347) (hx : AuxStruct23.complexContinuousNormDef_2) (aux_sym_7180 : auxDef_12483) : auxDef_13838 := by
  classical
  rintro T D D' o α C M₀ m M w ⟨d, h⟩ p₀ t₀ is p t wt A l
  obtain ⟨μ, aux_sym_3731, mu⟩ := linear_map_complex_ne_zero_lem_2 h aux_sym_7180 m p l
  let v : aux_sym_3583 D'.n ℝ → (Fin T.k → Fin (C.r M)) → ℂ := fun y I => ∏ i, C.θ M y (I i)
  have aux_sym_4243 : ∀ I, D'.AuxStruct153 M (T.k * w) (v · I) := fun I => mul_comm w _ ▸ (wt.2 _ _).2 ⟨_, aux_decl_168 ℂ I, fun y _ => by simp [v]⟩
  have v0 : ∀ y ∈ D'.X, ∃ J, v y J ≠ 0 ∧ (D'.aux_sym_3590 y → ∀ I, v y I / v y J ∈ aux_sym_4014) := fun y k =>
    let ⟨i, n⟩ := Function.ne_iff.1 ((C.base M p t).1.model.ne y k)
    ⟨fun _ => i, Finset.prod_ne_zero_iff.2 fun _ _ => n, fun c I => Finset.prod_div_distrib (G := ℂ) _ _ ▸
      prod_mem fun _ _ => aux_sym_2902.AuxStruct26.aux_lem_6553 aux_sym_1524 aux_sym_1033 aux_sym_9575 C p t c _ _⟩
  have aux_sym_638 := fun y (c : D'.aux_sym_3590 y) => aux_eq_lem_13436 h p₀ t₀ is c.1 (aux_sym_2902.AuxStruct26.aux_lem_6553 aux_sym_1524 aux_sym_1033 aux_sym_9575 C p₀ t₀ c)
  obtain ⟨y₀, c₀⟩ : ∃ y, D'.aux_sym_3590 y := by_contra fun n =>
    one_ne_zero (aux_eq_zero_lem_1563 aux_sym_1033 hx (one_mem (aux_sym_10006 D')) (fun y c => (n ⟨y, c⟩).elim) _ aux_sym_10665.P.aux_sym_4150)
  obtain ⟨x₀, rfl, r₀⟩ := aux_sym_638 y₀ c₀
  obtain ⟨I₀, n₀, -⟩ := v0 _ c₀.1
  obtain ⟨Λ, n₁⟩ := Module.Projective.exists_dual_ne_zero aux_sym_4014 (mul_ne_zero (pow_ne_zero w (aux_sym_3731 x₀)) n₀)
  choose b aux_sym_8407 aux_sym_6691 aux_sym_5404 using fun I => (mu w).2 _ (aux_sym_4243 I) Λ
  choose G aux_sym_10825 G2 using fun I => (mu w).1 _ (aux_sym_8407 I) (aux_sym_6691 I)
  have par : ∀ I J, ∀ y ∈ D'.X, G I y * v y J - G J y * v y I = 0 := fun I J => aux_eq_zero_lem_1563 aux_sym_1033 hx
    (sub_mem ((aux_sym_10006 D').mul_mem (aux_sym_10825 I).1 (aux_sym_4243 J).1) ((aux_sym_10006 D').mul_mem (aux_sym_10825 J).1 (aux_sym_4243 I).1)) fun y c => by
      obtain ⟨x, rfl, r⟩ := aux_sym_638 y c
      obtain ⟨K, n, q⟩ := v0 _ c.1
      have e : ∀ I, μ x ^ w * G I (aux_sym_283 o α x) = v (aux_sym_283 o α x) I / v (aux_sym_283 o α x) K * Λ (μ x ^ w * v (aux_sym_283 o α x) K) := fun I => by
        rw [← G2, aux_sym_5404 I x r]
        refine (congrArg (fun s => (Λ s).1) ?_).trans (congrArg Subtype.val (Λ.map_smul ⟨_, q c I⟩ _))
        change _ = _ / _ * _
        field_simp
      refine mul_left_cancel₀ (pow_ne_zero w (aux_sym_3731 x)) ?_
      simp only [Pi.sub_apply, Pi.mul_apply, mul_sub, ← mul_assoc, e]; ring
  choose a ha using fun I => show ∃ a : _ → ℂ, ∀ y ∈ D'.X, a ⬝ᵥ v y = G I y by
    obtain ⟨P, k, e⟩ := (wt.2 _ _).1 (mul_comm w _ ▸ aux_sym_10825 I)
    obtain ⟨ι, _, c, J, rfl⟩ := aux_sym_1319 k
    exact ⟨∑ i, Pi.single (J i) (c i), fun y q => by simp [e y q, sum_dotProduct, v]⟩
  obtain ⟨s, hs⟩ : ∃ s, ∀ I, ∀ y ∈ D'.X, G I y - s * v y I = 0 := by_contra fun n => by
    choose I hI using fun s => not_forall.1 (not_exists.1 n s)
    obtain ⟨s, q⟩ := eq_zero_of_complex_finset_lem aux_sym_10256 (Module.End.finite_hasEigenvalue (Matrix.of a).mulVecLin).toFinset _ (fun s =>
      sub_mem (aux_sym_10825 (I s)).1 ((aux_sym_10006 D').smul_mem (aux_sym_4243 (I s)).1 s)) fun y k => by
        obtain ⟨J, n, -⟩ := v0 y k
        have e : ∀ I, G I y = G J y / v y J * v y I := fun I => by rw [div_mul_eq_mul_div, eq_div_iff n, ← sub_eq_zero, par I J y k]
        exact Finset.prod_eq_zero ((Set.Finite.mem_toFinset _).2 (Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2
          (_root_.funext fun I => (ha I y k).trans (e I)), fun z => n (congrFun z J)⟩)) (sub_eq_zero.2 (e _))
    exact hI s q
  have e : ∀ x I, T.ev x (b I) = v (aux_sym_283 o α x) I * (s * μ x ^ w) := fun x I => by
    rw [G2, sub_eq_zero.1 (hs I _ (aux_lem_10371 h x))]; ring
  have s0 : s ≠ 0 := fun z => n₁ (Subtype.ext ((aux_sym_5404 I₀ x₀ r₀).symm.trans (by simp [e, z])))
  refine ⟨b, fun x => s * μ x ^ w, fun I => ⟨aux_sym_6691 I, aux_sym_8407 I, fun x => ⟨mul_ne_zero s0 (pow_ne_zero _ (aux_sym_3731 x)), (e x I).trans (mul_comm _ _)⟩⟩,
    fun j f k dg => ?_⟩
  obtain ⟨G, g1, g2⟩ := (mu _).1 f k dg
  obtain ⟨P, k, q⟩ := (wt.2 (j * T.k) G).1 (by rwa [← mul_assoc, mul_comm])
  obtain ⟨Q, k', q'⟩ := aux_sym_7313 k
  have : (T.ev · f) = (s ^ j)⁻¹ • aeval (fun I x => T.ev x (b I)) Q := _root_.funext fun x => by
    simp only [Pi.smul_apply, aeval_eq_of_mvpoly_complex_lem_4, e, aeval_eq_of_mvpoly_lem_43 k', g2, q _ (aux_lem_10371 h x), v, q', smul_eq_mul, mul_pow, pow_mul, coe_aeval_eq_eval, aeval_eq_eval]
    field_simp
  obtain ⟨ι, _, c, J, rfl⟩ := aux_sym_1319 k'
  obtain ⟨P, aux_sym_7635, aux_sym_4725⟩ := (Submodule.span_eq ((homogeneousSubmodule _ aux_sym_4014 j).map (aeval b).toLinearMap)).le (submodule_mem_of_complex_lem (f := f) (by
    rw [this, map_sum]
    refine Submodule.smul_mem _ _ (sum_mem fun i _ => ?_)
    rw [← smul_eq_C_mul, map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨_, aux_decl_168 aux_sym_4014 (J i), rfl⟩, by ext x; simp⟩)))
  exact ⟨P, aux_sym_7635, aux_sym_4725.symm⟩

end aux_sym_6671.aux_sym_67.B

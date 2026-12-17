import Proofs.MvPolynomial.MvpolyPolyMatrixLe33
import Proofs.Matrix.MatrixDetFinrank20
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6529.AuxNs5161
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_10278 aux_sym_6671.aux_sym_10665.P aux_sym_6671.aux_sym_6529.aux_sym_7990 aux_sym_9078.aux_sym_3096 MvPolynomial
open W (auxDef_2239 aux_sym_1372 aux_sym_816 auxDef_194 aux_sym_8415 matrixDef_334 aux_sym_2678 AuxNs5263 aux_sym_5458 aux_sym_4831 aux_sym_2804 aux_sym_11009 aux_decl_190 Int AuxNs292 AuxNs173 aux_sym_1830)
open aux_sym_10665 (aux_sym_364 aux_decl_156 auxDef_10560)
open W.aux_sym_3091 (aux_sym_6646)

theorem finrank_complex_ne_zero_of_submodule_lem {O 𝓕 V : Type} [CommRing O] [IsDomain O] [Algebra ℂ O] [CommRing 𝓕] [Algebra ℂ 𝓕] [AddCommGroup V] [Module ℂ V]
    {E : ℕ → Submodule ℂ O} (o : 1 ∈ E 0) (mul : ∀ {a b x y}, x ∈ E a → y ∈ E b → x * y ∈ E (a + b)) (ρ : O →ₐ[ℂ] 𝓕) (Φ : V →ₗ[ℂ] 𝓕)
    {k Q : ℕ} [Module.Finite ℂ (E k)] (aux_sym_4091 : ∀ j ≤ 3 * Q + k, ∀ g ∈ E j, ρ g = 0 → g = 0) {S : Set V}
    (aux_sym_8265 : ∀ x ∈ Submodule.span ℂ S, ∃ u ∈ E k, ∃ w ≤ Q, ∃ v ∈ E w, v ≠ 0 ∧ ρ v * (ρ u - Φ x) = 0)
    (aux_sym_6786 : ∀ u ∈ E k, ∃ x ∈ Submodule.span ℂ S, Φ x = ρ u) : ∃ b : Module.Basis (Fin (Module.finrank ℂ (E k))) ℂ (E k),
      ∃ w ≤ Module.finrank ℂ (E k) * Q, ∃ v ∈ E w, v ≠ 0 ∧ ∀ i, ∃ x ∈ S, ρ v * (ρ (b i) - Φ x) = 0 := by
  let G := fun x (u : E k) => ∃ w ≤ Q, ∃ v ∈ E w, v ≠ 0 ∧ ρ v * (ρ u - Φ x) = 0
  have a : ∀ x ∈ Submodule.span ℂ S, ∃ u ∈ Submodule.span ℂ {u | ∃ x ∈ S, G x u}, G x u := fun x h => by
    induction h using Submodule.span_induction with
    | mem x m =>
      obtain ⟨u, p, q⟩ := aux_sym_8265 x (Submodule.subset_span m)
      exact ⟨⟨u, p⟩, Submodule.subset_span ⟨x, m, q⟩, q⟩
    | zero => exact ⟨0, zero_mem _, 0, Q.zero_le, 1, o, one_ne_zero, by simp⟩
    | smul c x _ p =>
      obtain ⟨u, p, w, l, v, m, n, e⟩ := p
      exact ⟨c • u, Submodule.smul_mem _ _ p, w, l, v, m, n, by
        rw [SetLike.val_smul, map_smul, map_smul, ← smul_sub, mul_smul_comm, e, smul_zero]⟩
    | add x y s t p q =>
      obtain ⟨⟨u, p, w, l, v, m, n, e⟩, u', p', w', l', v', m', n', e'⟩ := p, q
      obtain ⟨u₃, p₃, w₃, l₃, v₃, m₃, n₃, e₃⟩ := aux_sym_8265 _ (add_mem s t)
      obtain rfl := sub_eq_zero.1 ((mul_eq_zero.1 (aux_sym_4091 _ (by omega) _ (mul (mul (mul m m') m₃) (sub_mem p₃ (u + u').2)) (by
        simp only [map_mul, map_sub, map_add, AddMemClass.coe_add] at e₃ ⊢
        linear_combination ρ v * ρ v' * e₃ - ρ v' * ρ v₃ * e - ρ v * ρ v₃ * e'))).resolve_left (mul_ne_zero (mul_ne_zero n n') n₃))
      exact ⟨u + u', add_mem p p', w₃, l₃, v₃, m₃, n₃, e₃⟩
  have t : ⊤ ≤ Submodule.span ℂ {u | ∃ x ∈ S, G x u} := fun u _ => by
    obtain ⟨x, m, e⟩ := aux_sym_6786 u u.2
    obtain ⟨u', p, w, l, v, q, n, e'⟩ := a x m
    rwa [← show u' = u from Subtype.ext (sub_eq_zero.1 ((mul_eq_zero.1 (aux_sym_4091 _ (by omega) _ (mul q (sub_mem u'.2 u.2)) (by
      rwa [map_mul, map_sub, ← e]))).resolve_left n))]
  let b := (Module.Basis.ofSpan t).reindex ((Module.Basis.ofSpan t).indexEquiv (Module.finBasis ℂ (E k)))
  choose x x1 w l v m n e using fun i => Module.Basis.ofSpan_subset t ⟨_, (Module.Basis.reindex_apply _ _ i).symm.trans (rfl : _ = b i)⟩
  refine ⟨b, ∑ i, w i, (Finset.sum_le_card_nsmul _ _ Q fun i _ => l i).trans_eq (by simp), ∏ i, v i, ?_,
    Finset.prod_ne_zero_iff.2 fun i _ => n i, fun i => ⟨x i, x1 i, ?_⟩⟩
  · exact Finset.cons_induction (motive := fun s => ∏ i ∈ s, v i ∈ E (∑ i ∈ s, w i)) o
      (fun i s _ h => by rw [Finset.prod_cons, Finset.sum_cons]; exact mul (m i) h) _
  · rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), map_mul, mul_assoc, e, mul_zero]
theorem sum_of_complex_lem_25 {ι : Type} [Fintype ι] {B : ℝ} {f : ι → ℂ} (h : ∀ i, aux_sym_1830 B (f i)) : aux_sym_1830 (Fintype.card ι + B) (∑ i, f i) := by
  simpa using aux_sym_6671.W.aux_sym_3091.aux_sym_378 Finset.univ 1 f (fun i _ => h i) (B' := Fintype.card ι) (by
    simpa using (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
theorem of_complex_lem_708 {B : ℝ} {x y : ℂ} (a : aux_sym_1830 B x) (b : aux_sym_1830 B y) : aux_sym_1830 (2 + B) (x - y) := by
  simpa [sub_eq_add_neg] using sum_of_complex_lem_25 (f := ![x, -y]) fun i => by
    fin_cases i; exacts [a, by simpa using aux_sym_6671.W.aux_sym_3091.aux_sym_6061 b 1]
variable {D : AuxStruct54} {Γ : Subgroup (aux_sym_5527 D.n)} {γ : aux_sym_5527 D.n} {l : aux_sym_5046 D.n ℚ} {k : ℕ} {f : aux_sym_3583 D.n ℝ → ℂ} {y : aux_sym_3583 D.n ℝ}
theorem aux_lem_4607 (c : aux_sym_298.AuxStruct68 D) (h : γ ∈ D.aux_sym_5807 3) (m : AuxNs462 D (aux_sym_3395 γ * l * aux_sym_3395 γ⁻¹) f) : AuxNs462 D l fun y => f (aux_sym_47 γ y) := by
  obtain ⟨a, C, j, b⟩ := m
  obtain ⟨K, K0, q⟩ := (LinearMap.toContinuousLinearMap (γ.1.map (Int.cast : ℤ → ℝ)).mulVecLin).bound
  refine ⟨(aux_sym_8271 c).2 ((((aux_sym_8271 c).1 a).comp (c.aux_sym_5811 γ (aux_decl_416 h)).differentiableOn fun v x =>
    (c.bij.2 _ (aux_sym_9938 (aux_decl_416 h) (c.bij.1 v x).1)).1).congr fun v x =>
      congrArg f (c.bij.2 _ (aux_sym_9938 (aux_decl_416 h) (c.bij.1 v x).1)).2.1.symm), |C| * (1 + K) ^ j, j, fun y x => (b _ (aux_mem_lem_43 h x)).trans ?_⟩
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (by
    nlinarith [norm_nonneg y, show ‖aux_sym_47 γ y‖ ≤ K * ‖y‖ from q y]) j) (by positivity) (abs_nonneg C)
theorem of_complex_lem_753 {m : ℕ} {φ : aux_sym_3583 D.n ℝ → Fin m → ℂ} (h : ∀ j, aux_sym_4509 D Γ l k (φ · j)) (x : Fin m → ℂ) : aux_sym_4509 D Γ l k fun y => x ⬝ᵥ φ y :=
  ⟨Finset.sum_fn Finset.univ (fun j => x j • fun y => φ y j) ▸ Finset.sum_induction _ (AuxNs462 D l) (fun _ _ => of_complex_lem_553) complex_lem_89
    fun j _ => of_complex_lem_653 (h j).1 _, fun γ g e y a => by
      beta_reduce
      rw [show φ (aux_sym_47 γ y) = D.aux_sym_9256 (aux_sym_364 D γ) y ^ k • φ y from funext fun j => (h j).2 γ g e y a, dotProduct_smul]; rfl⟩
theorem aux_eq_lem_16433 (cn : auxDef_10560) (δ : aux_sym_5527 D.n) (h : γ ∈ D.aux_sym_5807 3) (m : y ∈ D.X) :
    D.aux_sym_9256 (aux_sym_364 D (δ * γ)) y = D.aux_sym_9256 (aux_sym_364 D δ) (aux_sym_47 γ y) * D.aux_sym_9256 (aux_sym_364 D γ) y := by rw [aux_sym_1428, (aux_sym_8275 cn (aux_decl_416 h) m).2.1]

theorem aux_sym_6920 (cn : auxDef_10560) (aux_sym_1771 : aux_sym_298.auxDef_11976) (aux_sym_10256 : F.aux_sym_3740) (aux_sym_6407 : auxDef_13518) (aux_sym_9439 : auxDef_10271) (aux_sym_4091 : auxDef_2806) (aux_sym_8265 : auxDef_9209) : auxDef_1129 := fun η aux_sym_5940 D₀ y₀ t₀ C n => by
  classical
  obtain ⟨⟨c₀, _, -, h0⟩, c₂, h2⟩ := aux_sym_6407 D₀ y₀ t₀ C n, aux_sym_9439 D₀ C.aux_sym_10990.1 n
  obtain ⟨⟨c₃, _, -, h3⟩, c₁, _, -, h1⟩ := aux_sym_4091 D₀ y₀ t₀ C n, aux_sym_8265 η aux_sym_5940 D₀ y₀ t₀ C n
  obtain ⟨a₁, p1⟩ : aux_sym_5800 fun W => (W + 3 * W ^ c₁) ^ c₃ + W ^ c₂ * W * W ^ n * W ^ c₁ := by pb
  obtain ⟨a₂, p2⟩ : aux_sym_5800 fun W => 2 * (2 * W) ^ c₀ * W := by pb
  obtain ⟨a₃, aux_sym_838⟩ : aux_sym_5800 fun W => W ^ a₂ + (W ^ a₂ * (2 + 5 * W + W ^ a₂) + 2 * W) := by pb
  beta_reduce at p1 p2 aux_sym_838
  refine ⟨a₁ + c₁ + a₃ + 1, (), trivial, fun D ι X t s hn b E Γ Y B k β F L hB h_step_31829 hF => ?_⟩
  obtain ⟨S, hS⟩ : ∃ S, S = X + Y + k + 2 := ⟨_, rfl⟩
  rw [← hS] at hB ⊢
  have aux_sym_7370 : 2 ≤ S := by omega
  have q0 : ∀ c ≤ a₁ + c₁ + a₃ + 1, S ^ c ≤ B := fun c v => (Nat.pow_le_pow_right (by omega) v).trans hB
  have aux_sym_7659 : S ≤ B := by simpa using q0 1 (by omega)
  have aux_sym_1323 := (p1 S aux_sym_7370).trans (Nat.pow_le_pow_right (by omega) (show a₁ ≤ a₁ + c₁ + a₃ + 1 by omega))
  obtain ⟨c, -⟩ := aux_sym_1771 D
  haveI := aux_sym_94 (aux_sym_4779 aux_sym_10256 D)
  obtain ⟨𝓛, l1, o⟩ := h0 D ι X t s hn b E Γ Y B L
  generalize hT : B ^ (a₁ + c₁ + a₃ + 1) = T at hF
  have T1 : B ^ c₁ ≤ T := hT ▸ Nat.pow_le_pow_right (by omega) (by omega)
  have aux_sym_1183 : B ≤ T := hT ▸ Nat.le_self_pow (by omega) B
  choose m φ m1 aux_sym_1112 using fun i l => show ∃ (m : ℕ) (φ : aux_sym_3583 D.n ℝ → Fin m → ℂ), m ≤ β ∧ (aux_sym_10258 D B (t i) l → _) from
    (em (aux_sym_10258 D B (t i) l)).elim (fun h => (hF.2 i l h).imp fun _ a => a.imp fun _ a => ⟨a.1, fun _ => a.2⟩)
      fun h => ⟨0, 0, by simpa using h_step_31829, fun a => (h a).elim⟩
  let R := fun l => Classical.epsilon fun l' => l' ∈ 𝓛 ∧ ∃ γ ∈ Γ, aux_sym_3395 γ * l * aux_sym_3395 γ⁻¹ = l'
  have aux_sym_4629 : ∀ (γ δ : aux_sym_5527 D.n) l, aux_sym_3395 γ * (aux_sym_3395 δ * l * aux_sym_3395 δ⁻¹) * aux_sym_3395 γ⁻¹ = aux_sym_3395 (γ * δ) * l * aux_sym_3395 (γ * δ)⁻¹ := fun γ δ l => by
    simp only [_root_.mul_inv_rev, aux_eq_lem_7136, mul_assoc]
  have aux_sym_6736 : ∀ l, ∀ δ ∈ Γ, R (aux_sym_3395 δ * l * aux_sym_3395 δ⁻¹) = R l := fun l δ d => congrArg Classical.epsilon (_root_.funext fun l' => propext (and_congr_right'
    ⟨fun ⟨γ, g, e⟩ => ⟨_, mul_mem g d, aux_sym_4629 γ δ l ▸ e⟩, fun ⟨γ, g, e⟩ => ⟨_, mul_mem g (inv_mem d), by rwa [aux_sym_4629, inv_mul_cancel_right]⟩⟩))
  choose! aux_sym_7689 g g1 g2 using fun i l (h : aux_sym_10258 D B (t i) l) => show R l ∈ 𝓛 ∧ ∃ γ ∈ Γ, aux_sym_3395 γ * l * aux_sym_3395 γ⁻¹ = R l from
    Classical.epsilon_spec (p := fun l' => l' ∈ 𝓛 ∧ ∃ γ ∈ Γ, aux_sym_3395 γ * l * aux_sym_3395 γ⁻¹ = l') ((o i l h).2.1.elim fun γ a => ⟨_, a.2, γ, a.1, rfl⟩)
  have aux_sym_4211 : ∀ i l, aux_sym_10258 D B (t i) l → aux_sym_10258 D B (t i) (R l) := fun i l h => g2 i l h ▸ (o i l h).2.2 _ (g1 i l h)
  have aux_sym_9861 : ∀ i l, aux_sym_10258 D B (t i) l → ∀ y ∈ aux_sym_4831 D (aux_sym_1372 l), aux_sym_47 (g i l) y ∈ aux_sym_4831 D (aux_sym_1372 (R l)) := fun i l h y x =>
    g2 i l h ▸ aux_mem_lem_43 (L.1 (g1 i l h)) x
  let κ := Σ p : Fin 2 × 𝓛, Fin (m p.1 p.2)
  let J := fun i l y => D.aux_sym_9256 (aux_sym_364 D (g i l)⁻¹) (aux_sym_47 (g i l) y) ^ k
  have aux_sym_6704 : ∀ i l, aux_sym_10258 D B (t i) l → ∀ y ∈ D.X, J i l y * D.aux_sym_9256 (aux_sym_364 D (g i l)) y ^ k = 1 := fun i l h y x => by
    rw [← mul_pow, ← aux_eq_lem_16433 cn _ (L.1 (g1 i l h)) x, inv_mul_cancel, show aux_sym_364 D 1 = 1 from aux_eq_lem_9070, aux_eq_lem_13875 cn x, one_pow]
  let a := fun i l y (q : κ) => if q.1.1 = i ∧ q.1.2 = R l then φ _ _ (aux_sym_47 (g i l) y) q.2 * J i l y else 0
  have aux_sym_3354 : ∀ (x : κ → ℂ) i l h y (p : 𝓛), p = R l → a i l y ⬝ᵥ x = (fun j => x ⟨(i, p), j⟩) ⬝ᵥ φ i p (aux_sym_47 (g i l) y) * J i l y :=
    fun x i l (h : aux_sym_10258 D B (t i) l) y p e => by
      rw [dotProduct, Fintype.sum_sigma, Finset.sum_eq_single (i, p) (fun q _ n => Finset.sum_eq_zero fun j _ => by
        simp only [a]; rw [if_neg fun z => n (Prod.ext z.1 (Subtype.ext (z.2.trans e.symm))), zero_mul]) (by simp), dotProduct,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by simp only [a]; rw [if_pos ⟨trivial, e⟩]; ring
  have aux_sym_10448 : ∀ i l y, aux_sym_10258 D B (t i) l → aux_sym_816 l y = y → aux_sym_5458 D T y → ∃ σ : ℂ, σ ≠ 0 ∧ aux_sym_1830 (β + β) (σ * F i l y) ∧
      ∀ q, aux_sym_1830 (β + β) (σ * a i l y q) := fun i l y h e x => by
    obtain ⟨n, ⟨-, σ, s0, s1⟩, -⟩ := (aux_sym_1112 i _ (aux_sym_4211 i l h)).2 _ (aux_sym_9861 i l h y ⟨x.1.1, e⟩).2 (aux_lem_17380 (L.1 (g1 i l h)) x)
    obtain ⟨-, τ, t0, t1⟩ := ((aux_sym_1112 i l h).2 y e x).2.2 _ (g1 i l h)
    have j := aux_sym_6704 i l h y x.1.1
    rw [g2 i l h] at t1
    refine ⟨_, mul_ne_zero (mul_ne_zero (mul_ne_zero s0 t0) n) (right_ne_zero_of_mul_eq_one j), ?_, ?_⟩
    · convert aux_sym_6671.W.aux_sym_3091.mul (s1 none) (t1 1) using 1
      simp only [Option.elim, Matrix.cons_val]; ring
    rintro ⟨⟨i', l', v⟩, q⟩
    simp only [a]
    split_ifs with z
    · obtain ⟨rfl, rfl⟩ := z
      convert aux_sym_6671.W.aux_sym_3091.mul (s1 (some q)) (t1 0) using 1
      simp only [Option.elim, Matrix.cons_val]
      linear_combination σ * τ * F i' (R l) (aux_sym_47 (g i' l) y) * φ i' (R l) (aux_sym_47 (g i' l) y) q * j
    · rw [mul_zero]; exact aux_sym_6671.W.aux_sym_3091.aux_sym_256
  choose σ s0 s1 using fun p : {p : (Fin 2 → aux_sym_5046 D.n ℚ) × aux_sym_3583 D.n ℝ // (∀ i, aux_sym_10258 D B (t i) (p.1 i)) ∧ auxDef_11276 D (aux_sym_816 ι y₀) t η T p.1 p.2} =>
    show ∃ σ : ℂ, σ ≠ 0 ∧ ∀ q, aux_sym_1830 (2 + 5 * β) ((σ • (a 0 (p.1.1 0) p.1.2 - a 1 (p.1.1 1) p.1.2)) q) by
      obtain ⟨⟨l, x⟩, u, v⟩ := p
      choose σ s0 s1 s2 using fun i => aux_sym_10448 i (l i) x (u i) (v.2.1 i) v.1
      obtain ⟨-, τ, t0, t1⟩ := hF.1 l x u v
      have n := fun i => mul_ne_zero (s0 i) ((aux_sym_1112 i _ (u i)).2 x (v.2.1 i) v.1).1
      refine ⟨_, mul_ne_zero (mul_ne_zero (n 0) (n 1)) t0, fun q => ?_⟩
      convert of_complex_lem_708 (aux_sym_6671.W.aux_sym_3091.mul (aux_sym_6671.W.aux_sym_3091.mul (s2 0 q) (s1 1)) (t1 0)) (aux_sym_6671.W.aux_sym_3091.mul (aux_sym_6671.W.aux_sym_3091.mul (s2 1 q) (s1 0)) (t1 1)) using 1
      · ring
      · simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  have hz := aux_sym_6646 _ κ _ _ (Fintype.card κ) (by positivity) s1 ((Submodule.finrank_le _).trans_eq (Module.finrank_fintype_fun_eq_card ℂ))
  obtain ⟨_, d⟩ := finrank_complex_le_of_lin_indep_lem L.1 fun j f => h2 D ι X Γ Y k j f s hn b L
  have key := fun aux_sym_8265 => finrank_complex_ne_zero_of_submodule_lem (E := aux_sym_8258 D Γ) (fun _ _ _ _ _ => by simp) aux_mem_lem_790 (aux_sym_8154 D t B)
    (of fun p : aux_sym_8736 D t B => a p.1.1 p.1.2.1 p.1.2.2).mulVecLin (k := k) (Q := S ^ c₁) (fun j l g m z => by
      obtain ⟨g, a, rfl⟩ := aux_eq_lem_439 L.1 m
      exact Subtype.ext (funext fun y => h3 D ι X t s hn b E Γ Y j B g L ((Nat.pow_le_pow_left (by omega) _).trans
        ((Nat.le_add_right _ _).trans (aux_sym_1323.trans hB))) a (fun l y u v x => congrFun z ⟨(0, l, y), u, x.1.1, v⟩) y y.2))
    aux_sym_8265 fun u hu => by
      obtain ⟨u, u1, rfl⟩ := aux_eq_lem_439 L.1 hu
      choose! x hx using fun (p : Fin 2 × 𝓛) h => (aux_sym_1112 p.1 p.2 h).1.2 u ⟨of_complex_lem_660 u1.1 _, fun γ g _ y m => eq_of_subgroup_complex_lem_7 u1 g m.1⟩
      have e : ∀ i l, aux_sym_10258 D B (t i) l → ∀ y ∈ aux_sym_4831 D (aux_sym_1372 l), a i l y ⬝ᵥ (fun q => x q.1 q.2) = u y := fun i l h y m => by
        rw [aux_sym_3354 _ i l h y ⟨_, aux_sym_7689 i l h⟩ rfl, ← hx (i, ⟨_, aux_sym_7689 i l h⟩) (aux_sym_4211 i l h) _ (aux_sym_9861 i l h y m), eq_of_subgroup_complex_lem_7 u1 (g1 i l h) m.1]
        linear_combination u y * aux_sym_6704 i l h y m.1
      exact ⟨_, hz _ fun p => by rw [smul_dotProduct, sub_dotProduct, e _ _ (p.2.1 0) _ ⟨p.2.2.1.1.1, p.2.2.2.1 0⟩,
        e _ _ (p.2.1 1) _ ⟨p.2.2.1.1.1, p.2.2.2.1 1⟩, sub_self, smul_zero], funext fun p => e _ _ p.2.1 _ p.2.2⟩
  refine (key fun x hx => ?_).elim fun bs ⟨w, aux_sym_3055, v, v1, v2, v3⟩ => ?_
  swap
  · obtain ⟨z, aux_sym_7014, aux_sym_619, aux_sym_2634⟩ := lin_indep_complex_eq_lem_4 L.1 bs
    obtain ⟨v, aux_sym_5719, rfl⟩ := aux_eq_lem_439 L.1 v1
    refine ⟨_, z, w, v, aux_sym_619, aux_sym_7014, aux_sym_3055.trans ((Nat.mul_le_mul_right _ (d.trans (Nat.mul_le_mul (by gcongr <;> omega)
      ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (aux_le_lem_2449.trans hn)))))).trans
        ((Nat.le_add_left _ _).trans aux_sym_1323)), ⟨aux_sym_5719, by_contra fun z => v2 (Subtype.ext (funext fun y => by_contra fun n => z ⟨y, y.2, n⟩))⟩,
      fun l y h e x v0 => ?_⟩
    obtain ⟨τ, t0, t1, t2⟩ := aux_sym_10448 0 l y h e (aux_lem_29261 x aux_sym_1183)
    obtain ⟨W, hW⟩ : ∃ W, W = B + ⌊β⌋₊ + 2 := ⟨_, rfl⟩
    have aux_sym_8407 : β ≤ W := by rw [hW]; push_cast; linarith [Nat.lt_floor_add_one β, B.cast_nonneg (α := ℝ)]
    have aux_sym_6691 : Fintype.card κ ≤ W ^ a₂ := le_trans (by
      rw [Fintype.card_sigma]
      refine (Finset.sum_le_card_nsmul _ _ W fun p _ => by rw [Fintype.card_fin]; exact mod_cast (m1 _ _).trans aux_sym_8407).trans ?_
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, smul_eq_mul]
      gcongr
      exact l1.trans (Nat.pow_le_pow_left (by omega) _)) (p2 W (by omega))
    have aux_sym_5404 : Fintype.card κ + (Fintype.card κ * (2 + 5 * β + Fintype.card κ) + (β + β)) ≤ (B + β + 2) ^ (a₁ + c₁ + a₃ + 1) := by
      have h_step_27774 : (Fintype.card κ : ℝ) ≤ W ^ a₂ := by exact mod_cast aux_sym_6691
      have aux_sym_9087 : ((W : ℝ) ^ a₂ + (W ^ a₂ * (2 + 5 * W + W ^ a₂) + 2 * W)) ≤ W ^ (a₁ + c₁ + a₃ + 1) := by
        exact mod_cast (aux_sym_838 W (by omega)).trans (Nat.pow_le_pow_right (by omega) (by omega))
      refine le_trans (by rw [← two_mul]; gcongr) (aux_sym_9087.trans (pow_le_pow_left₀ W.cast_nonneg ?_ _))
      rw [hW]; push_cast; linarith [Nat.floor_le h_step_31829]
    refine ⟨fun z => ((aux_sym_1112 0 l h).2 y e (aux_lem_29261 x aux_sym_1183)).1 (congrFun z none), τ, t0, fun o => aux_sym_6671.W.aux_sym_3091.mono ?_ aux_sym_5404⟩
    rcases o with _ | i
    · exact aux_sym_6671.W.aux_sym_3091.mono t1 (by rw [← add_assoc]; exact le_add_of_nonneg_left (by positivity))
    obtain ⟨u, u1, aux_sym_8753⟩ := v3 i
    have := sub_eq_zero.1 ((mul_eq_zero.1 (congrFun aux_sym_8753 ⟨(0, l, y), h, x.1.1, e⟩)).resolve_left v0)
    convert sum_of_complex_lem_25 fun q => aux_sym_6671.W.aux_sym_3091.mul (u1.2 q) (t2 q) using 1
    change τ * z y i = _
    rw [(aux_sym_2634 i ⟨y, x.1.1⟩).trans this]
    exact (Finset.mul_sum _ _ _).trans (Finset.sum_congr rfl fun q _ => by simp only [of_apply]; ring)
  clear key hz s1 aux_sym_10448 h0 h2 h3 p1 p2 aux_sym_838 aux_sym_1323 hF aux_sym_6407 aux_sym_9439 aux_sym_4091 aux_sym_8265 aux_sym_10256 aux_sym_1771 l1 d hT aux_sym_1183 m1 hB
  refine (h1 D ι X t s hn b E Γ Y B L k (fun i l y => a i l y ⬝ᵥ x) (hS ▸ q0 _ (by omega))
    (of_subgroup_lem_17 ⟨fun i l h y m => ⟨?_, fun δ d => ?_⟩, fun l y u v => ?_⟩ T1)).elim
    fun u ⟨w, v, u1, aux_sym_3055, ⟨v1, y, aux_sym_2778, y2⟩, aux_sym_8753⟩ => ⟨mk u1, aux_mem_lem_710 u1, w, hS ▸ aux_sym_3055, mk v1, aux_mem_lem_710 v1, fun z => y2 (congrArg (aux_sym_5536 ⟨y, aux_sym_2778⟩) z), funext fun p =>
      mul_eq_zero.2 (or_iff_not_imp_left.2 fun n => sub_eq_zero.2 (aux_sym_8753 _ _ p.2.1 _ p.2.2 n))⟩
  · beta_reduce
    rw [funext fun y => aux_sym_3354 x i l h y ⟨_, aux_sym_7689 i l h⟩ rfl]
    obtain ⟨aux_sym_7167, C, j, aux_sym_4350⟩ := (aux_sym_10006 D).pow_mem (mem_of_complex_lem_2 cn (aux_sym_364 D (g i l)⁻¹)) k
    exact aux_lem_4607 c (L.1 (g1 i l h)) ((congrArg (aux_sym_10278.AuxNs462 D · _) (g2 i l h)).mpr (of_complex_lem_638 (of_complex_lem_753 (aux_sym_1112 i _ (aux_sym_4211 i l h)).1.1 _).1
      ⟨aux_sym_7167, C, j, fun y m => aux_sym_4350 y m.1⟩))
  · have h' := (o i l h).2.2 δ d
    have e := (of_complex_lem_753 (aux_sym_1112 i _ (aux_sym_4211 i l h)).1.1 fun j => x ⟨(i, ⟨_, aux_sym_7689 i l h⟩), j⟩).2 _ (mul_mem (mul_mem (g1 i _ h') d)
      (inv_mem (g1 i l h))) (by
        have := aux_sym_4629 (g i (aux_sym_3395 δ * l * aux_sym_3395 δ⁻¹) * δ * (g i l)⁻¹) (g i l) l
        rw [inv_mul_cancel_right, ← aux_sym_4629 _ δ, g2 i _ h', g2 i l h, aux_sym_6736 l δ d] at this
        generalize g i _ * δ * (g i l)⁻¹ = ε at this ⊢
        rw [← congrArg (· * aux_sym_3395 ε) this, mul_assoc _ (aux_sym_3395 ε⁻¹), (aux_eq_lem_12538 ε).2, mul_one]) _ (aux_sym_9861 i l h y m)
    have aux_sym_7167 := aux_eq_lem_16433 cn (g i (aux_sym_3395 δ * l * aux_sym_3395 δ⁻¹) * δ * (g i l)⁻¹) (L.1 (g1 i l h)) m.1
    rw [inv_mul_cancel_right, aux_eq_lem_16433 cn _ (L.1 d) m.1] at aux_sym_7167
    have aux_sym_4350 := congrArg (· ^ k) aux_sym_7167
    simp only [mul_pow, ← aux_sym_10665.P.aux_sym_10662, inv_mul_cancel_right] at aux_sym_4350 e
    beta_reduce
    rw [aux_sym_3354 x i l h y ⟨_, aux_sym_7689 i l h⟩ rfl, aux_sym_3354 x i _ h' _ ⟨_, aux_sym_7689 i l h⟩ (aux_sym_6736 l δ d).symm, ← aux_sym_10665.P.aux_sym_10662, e]
    have aux_sym_725 := aux_sym_6704 i l h y m.1
    have aux_sym_5151 := aux_sym_6704 i _ h' _ (aux_sym_9938 (aux_decl_416 (L.1 d)) m.1)
    generalize J i l y = A, J i _ (aux_sym_47 δ y) = A', _ ⬝ᵥ φ i _ (aux_sym_47 (g i l) y) = G at aux_sym_725 aux_sym_5151 ⊢
    linear_combination G * (D.aux_sym_9256 (aux_sym_364 D δ) y ^ k * A * aux_sym_5151 - A * A' * aux_sym_4350 -
      D.aux_sym_9256 (aux_sym_364 D (g i (aux_sym_3395 δ * l * aux_sym_3395 δ⁻¹) * δ * (g i l)⁻¹)) (aux_sym_47 (g i l) y) ^ k * A' * aux_sym_725)
  · have := (Submodule.span_le (p := LinearMap.ker (dotProductBilin ℂ ℂ _))).2 (fun _ h => h.1 ⟨(l, y), u, v⟩) hx
    rw [LinearMap.mem_ker, dotProductBilin_apply_apply, smul_dotProduct, sub_dotProduct] at this
    exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_left (s0 _))
end aux_sym_6671.aux_sym_6529.AuxNs5161

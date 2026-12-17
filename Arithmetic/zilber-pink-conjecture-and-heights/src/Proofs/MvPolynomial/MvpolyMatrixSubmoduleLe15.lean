import Proofs.MvPolynomial.MvpolyMatrixSubmodule76
import Proofs.General.AuxModule159
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix72
import Proofs.Matrix.MatrixDetLinIndep8
import Proofs.MvPolynomial.MvpolyMatrixSubgroup22
import Proofs.MvPolynomial.MvpolyMatrixDet191
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [aux_sym_4729.aux_sym_10314.Sc]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6529.AuxNs5161.H
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_10278 aux_sym_6671.aux_sym_10665.P aux_sym_6671.aux_sym_6529.aux_sym_7990 aux_sym_9078.aux_sym_3096 MvPolynomial
open W (auxDef_2239 aux_sym_1372 aux_sym_816 auxDef_194 aux_sym_8415 matrixDef_334 aux_sym_2678 AuxNs5263 aux_sym_5458 aux_sym_4831 aux_sym_2804 aux_sym_11009 aux_decl_190 Int AuxNs292 AuxNs173 aux_sym_1830)
open aux_sym_10665 (aux_sym_364 aux_decl_156 auxDef_10560)
open aux_sym_7303.P (aux_sym_6646)
variable {D : AuxStruct54} {Γ : Subgroup (aux_sym_5527 D.n)} {γ : aux_sym_5527 D.n} {l : aux_sym_5046 D.n ℚ} {k : ℕ} {f : aux_sym_3583 D.n ℝ → ℂ} {y : aux_sym_3583 D.n ℝ}
theorem aux_le_lem_10500 (c₀ c₁ c₂ c₃ n m : ℕ) (h : c₀ + c₁ + c₂ + c₃ + n = m) : ∃ a₁ a₂ a₃, a₁ + c₁ + a₃ + 1 ≤ (m + 9) * (m + 9) ∧
    (∀ W, 2 ≤ W → (W + 3 * W ^ c₁) ^ c₃ + W ^ c₂ * W * W ^ n * W ^ c₁ ≤ W ^ a₁) ∧ (∀ W, 2 ≤ W → 2 * (2 * W) ^ c₀ * W ≤ W ^ a₂) ∧
    ∀ W, 2 ≤ W → W ^ a₂ + (W ^ a₂ * (2 + 5 * W + W ^ a₂) + 2 * W) ≤ W ^ a₃ := by
  have ad : ∀ {W x y i j : ℕ}, 2 ≤ W → x ≤ W ^ i → y ≤ W ^ j → x + y ≤ W ^ (i + j + 1) := fun {W x y i j} w a b => by
    have u := a.trans (Nat.pow_le_pow_right (by omega) (i.le_add_right j))
    have v := b.trans (Nat.pow_le_pow_right (by omega) (j.le_add_left i))
    have := Nat.mul_le_mul_left (W ^ (i + j)) w
    rw [pow_succ]; omega
  have mu : ∀ {W x y i j : ℕ}, x ≤ W ^ i → y ≤ W ^ j → x * y ≤ W ^ (i + j) := fun a b => (Nat.mul_le_mul a b).trans_eq (pow_add _ _ _).symm
  have aux_sym_6979 : ∀ {W x i c : ℕ}, x ≤ W ^ i → x ^ c ≤ W ^ (i * c) := fun a => (Nat.pow_le_pow_left a _).trans_eq (pow_mul _ _ _).symm
  have co : ∀ {W c : ℕ}, 2 ≤ W → c ≤ W ^ c := fun w => (Nat.lt_pow_self w).le
  have o : ∀ W : ℕ, W ≤ W ^ 1 := fun W => (pow_one W).ge
  refine ⟨_, _, _, ?_, fun W w => ad w (aux_sym_6979 (ad w (o W) (mu (co w) le_rfl))) (mu (mu (mu le_rfl (o W)) le_rfl) le_rfl),
    fun W w => mu (mu (co w) (aux_sym_6979 (mu (co w) (o W)))) (o W),
    fun W w => ad w le_rfl (ad w (mu le_rfl (ad w (ad w (co w) (mu (co w) (o W))) le_rfl)) (mu (co w) (o W)))⟩
  nlinarith [Nat.mul_le_mul (show c₁ ≤ m by omega) (show c₃ ≤ m by omega)]
theorem aux_lem_8666 (cn : auxDef_10560) (aux_sym_1771 : aux_sym_298.auxDef_11976) (aux_sym_10256 : F.aux_sym_3740) (aux_sym_6407 : AuxNs883) (aux_sym_9439 : AuxNs6295) (aux_sym_4091 : AuxNs3214) (aux_sym_8265 : AuxNs5185) : aux_sym_6671.aux_sym_7303.AuxNs920 := fun η aux_sym_5940 D₀ y₀ t₀ C n => by
  classical
  obtain ⟨⟨c₀, _, -, h0⟩, c₂, h2⟩ := aux_sym_6407 D₀ y₀ t₀ C n, aux_sym_9439 D₀ C.aux_sym_10990.1 n
  obtain ⟨⟨c₃, _, -, h3⟩, c₁, _, -, h1⟩ := aux_sym_4091 D₀ y₀ t₀ C n, aux_sym_8265 η aux_sym_5940 D₀ y₀ t₀ C n
  obtain ⟨a₁, a₂, a₃, p0, p1, p2, aux_sym_838⟩ := aux_le_lem_10500 c₀ c₁ c₂ c₃ n _ rfl
  have b₀ : aux_sym_4729.aux_sym_10314.aux_sym_6738 ((aux_sym_4729.aux_sym_10314.aux_sym_1100 D₀ y₀ t₀).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 n).aux_decl_400 (aux_sym_4729.aux_sym_10314.aux_sym_9554 η)))
    (aux_sym_4729.aux_sym_10314.aux_sym_10453 ((c₀ + c₁ + c₂ + c₃ + n + 9) * (c₀ + c₁ + c₂ + c₃ + n + 9))) (aux_sym_4729.aux_sym_10314.aux_sym_326 80) := inferInstance
  refine .intro (a₁ + c₁ + a₃ + 1) (b := ⟨fun R s => Nat.le_trans p0 (b₀.le R s)⟩)
    ⟨(), trivial, fun D ι X t s hn b E Γ Y B k β F L hB h_step_31829 hF => ?_⟩
  clear p0 b₀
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
    · convert aux_sym_7303.P.mul (s1 none) (t1 1) using 1
      simp only [Option.elim, Matrix.cons_val]; ring
    rintro ⟨⟨i', l', v⟩, q⟩
    simp only [a]
    split_ifs with z
    · obtain ⟨rfl, rfl⟩ := z
      convert aux_sym_7303.P.mul (s1 (some q)) (t1 0) using 1
      simp only [Option.elim, Matrix.cons_val]
      linear_combination σ * τ * F i' (R l) (aux_sym_47 (g i' l) y) * φ i' (R l) (aux_sym_47 (g i' l) y) q * j
    · rw [mul_zero]; exact aux_sym_7303.P.aux_sym_256
  choose σ s0 s1 using fun p : {p : (Fin 2 → aux_sym_5046 D.n ℚ) × aux_sym_3583 D.n ℝ // (∀ i, aux_sym_10258 D B (t i) (p.1 i)) ∧ auxDef_11276 D (aux_sym_816 ι y₀) t η T p.1 p.2} =>
    show ∃ σ : ℂ, σ ≠ 0 ∧ ∀ q, aux_sym_1830 (2 + 5 * β) ((σ • (a 0 (p.1.1 0) p.1.2 - a 1 (p.1.1 1) p.1.2)) q) by
      obtain ⟨⟨l, x⟩, u, v⟩ := p
      choose σ s0 s1 s2 using fun i => aux_sym_10448 i (l i) x (u i) (v.2.1 i) v.1
      obtain ⟨-, τ, t0, t1⟩ := hF.1 l x u v
      have n := fun i => mul_ne_zero (s0 i) ((aux_sym_1112 i _ (u i)).2 x (v.2.1 i) v.1).1
      refine ⟨_, mul_ne_zero (mul_ne_zero (n 0) (n 1)) t0, fun q => ?_⟩
      convert of_complex_lem_708 (aux_sym_7303.P.mul (aux_sym_7303.P.mul (s2 0 q) (s1 1)) (t1 0)) (aux_sym_7303.P.mul (aux_sym_7303.P.mul (s2 1 q) (s1 0)) (t1 1)) using 1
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
    refine ⟨fun z => ((aux_sym_1112 0 l h).2 y e (aux_lem_29261 x aux_sym_1183)).1 (congrFun z none), τ, t0, fun o => aux_sym_7303.P.mono ?_ aux_sym_5404⟩
    rcases o with _ | i
    · exact aux_sym_7303.P.mono t1 (by rw [← add_assoc]; exact le_add_of_nonneg_left (by positivity))
    obtain ⟨u, u1, aux_sym_8753⟩ := v3 i
    have := sub_eq_zero.1 ((mul_eq_zero.1 (congrFun aux_sym_8753 ⟨(0, l, y), h, x.1.1, e⟩)).resolve_left v0)
    convert sum_of_complex_lem_25 fun q => aux_sym_7303.P.mul (u1.2 q) (t2 q) using 1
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
end aux_sym_6671.aux_sym_6529.AuxNs5161.H

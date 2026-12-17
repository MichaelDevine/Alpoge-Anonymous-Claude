import Proofs.MvPolynomial.MvpolyPolyMatrixLe33
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix72
import Proofs.Matrix.MatrixDetLinIndep8
import Proofs.MvPolynomial.MvpolyMatrixSubgroup22
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [aux_sym_4729.aux_sym_10314.Sc]
local instance (priority := 500) aux_sym_4729.aux_sym_10314.h_step_14878 {Sₜ h_step_18191} {h_step_6157 : Type} {h_step_54760 : h_step_6157 → ℝ} {w : h_step_6157 → ℕ} {h : h_step_6157 → ℕ} {a : h_step_6157 → ℕ} {κ : h_step_6157 → ℕ} [h_step_38883 : aux_sym_4729.aux_sym_10314.aux_sym_5701 Sₜ (aux_sym_4729.aux_sym_10314.aux_sym_4373 h_step_54760 fun h_step_10517 => delta% aux_sym_6671.aux_sym_6529.AuxNs5161.aux_sym_5581 (w h_step_10517) (h h_step_10517) (a h_step_10517) (κ h_step_10517)) h_step_18191] : aux_sym_4729.aux_sym_10314.aux_sym_5701 Sₜ (aux_sym_4729.aux_sym_10314.aux_sym_4373 h_step_54760 fun h_step_10517 => aux_sym_6671.aux_sym_6529.AuxNs5161.aux_sym_5581 (w h_step_10517) (h h_step_10517) (a h_step_10517) (κ h_step_10517)) h_step_18191 := h_step_38883
local instance aux_sym_4729.aux_sym_10314.h_step_31977 {Sₜ h_step_18191} {w : ℕ} {h : ℕ} {a : ℕ} {κ : ℕ} [h_step_38883 : aux_sym_4729.aux_sym_10314.aux_sym_5701 Sₜ (aux_sym_4729.aux_sym_10314.aux_sym_10453 (delta% aux_sym_6671.aux_sym_6529.AuxNs5161.aux_sym_5581 w h a κ)) h_step_18191] : aux_sym_4729.aux_sym_10314.aux_sym_5701 Sₜ (aux_sym_4729.aux_sym_10314.aux_sym_10453 (aux_sym_6671.aux_sym_6529.AuxNs5161.aux_sym_5581 w h a κ)) h_step_18191 := h_step_38883
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6529.AuxNs5161
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_10278 aux_sym_6671.aux_sym_10665.P aux_sym_6671.aux_sym_6529.aux_sym_7990 aux_sym_9078.aux_sym_3096 MvPolynomial
open W (auxDef_2239 aux_sym_1372 aux_sym_816 auxDef_194 aux_sym_8415 matrixDef_334 aux_sym_2678 AuxNs5263 aux_sym_5458 aux_sym_4831 aux_sym_2804 aux_sym_11009 aux_decl_190 Int AuxNs292 AuxNs173 aux_sym_1830)
open aux_sym_10665 (aux_sym_364 aux_decl_156 auxDef_10560)
variable {D : AuxStruct54} {Γ : Subgroup (aux_sym_5527 D.n)} {k : ℕ}
section
variable (D Γ) (y₀ : aux_sym_3583 D.n ℝ) (t : Fin 2 → aux_sym_5046 D.n ℚ) (η : ℝ) (B T : ℕ)
variable {D Γ y₀ t η B T}
end
theorem aux_lem_10845 (cn : auxDef_10560) (aux_sym_1771 : aux_sym_298.auxDef_11976) (aux_sym_10256 : F.aux_sym_3740) (aux_sym_6407 : AuxNs883) (aux_sym_7924 : AuxNs858) (fs : matrixComplexNormDef_4) (aux_sym_9439 : AuxNs6295) (aux_sym_4091 : AuxNs3214) (low : AuxNs2645) (aux_sym_2027 : AuxNs4179)
    (aux_sym_9317 : auxDef_9049) : AuxNs5185 := fun η aux_sym_5940 D₀ y₀ t₀ C n => by
  obtain ⟨c₀, _, -, h0⟩ := aux_sym_6407 D₀ y₀ t₀ C n
  obtain ⟨⟨c₁, h1⟩, c₂, h2⟩ := aux_sym_7924 n, aux_sym_9439 D₀ C.aux_sym_10990.1 n
  obtain ⟨⟨c₃, _, -, h3⟩, ⟨c₄, _, -, h4⟩, h_step_17870, _, -, h5⟩ := aux_sym_4091 D₀ y₀ t₀ C n, low D₀ y₀ t₀ C n, aux_sym_2027 η aux_sym_5940 D₀ y₀ t₀ C n
  obtain ⟨a₁, p1⟩ : aux_sym_4729.aux_sym_10314.aux_sym_5800 fun W => n.factorial * (W ^ c₂ * W) * (5 * (W + 3) ^ c₁ * W ^ (c₄ + h_step_17870)) ^ n + 1 := .aux_decl_157 <| show aux_sym_5800 _ from by pb
  obtain ⟨a₂, p2⟩ : aux_sym_4729.aux_sym_10314.aux_sym_5800 fun W => (W + 3) ^ c₁ * (n.factorial * (W ^ c₂ * W) * (2 * (W + 3) ^ c₁) ^ n * W ^ a₁) := .aux_decl_157 <| show aux_sym_5800 _ from by pb
  obtain ⟨a₃, aux_sym_838⟩ : aux_sym_4729.aux_sym_10314.aux_sym_5800 fun W => aux_sym_5581 ((W + 3) ^ c₁) (W ^ (c₄ + h_step_17870)) (W ^ a₁) (W * W ^ a₂) +
    (W ^ a₂ + 1) * aux_sym_5581 ((W + 3) ^ c₁) (W ^ (c₄ + h_step_17870)) (W ^ a₁) W := .aux_decl_157 <| show aux_sym_5800 _ from by unfold aux_sym_5581; pb
  obtain ⟨a₄, aux_sym_2364⟩ : aux_sym_4729.aux_sym_10314.aux_sym_5800 fun W => (W + 2 * W ^ a₃) ^ (c₃ + h_step_17870 + 1) := .aux_decl_157 <| show aux_sym_5800 _ from by pb
  beta_reduce at p1 p2 aux_sym_838 aux_sym_2364
  refine ⟨a₄ + h_step_17870, (), trivial, fun D ι X t s hn b E Γ Y B L k f hB hf => ?_⟩
  obtain ⟨S, hS⟩ : ∃ S, S = X + Y + k + 2 := ⟨_, rfl⟩
  rw [← hS] at hB ⊢
  have aux_sym_7370 : 2 ≤ S := by omega
  have aux_sym_1323 := (aux_sym_2364 S aux_sym_7370).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a₄ h_step_17870))
  have aux_sym_1492 : ∀ x c, x ≤ S + 2 * S ^ a₃ → c ≤ c₃ + h_step_17870 + 1 → x ^ c ≤ B := fun x c u v =>
    (Nat.pow_le_pow_left u c).trans ((Nat.pow_le_pow_right (by omega) v).trans (aux_sym_1323.trans hB))
  obtain ⟨c, -⟩ := aux_sym_1771 D
  have ir := aux_sym_4779 aux_sym_10256 D
  haveI := aux_sym_94 ir
  obtain ⟨w, r, aux_sym_6643, aux_sym_3055, z, aux_sym_7014, aux_sym_619⟩ := h1 D X hn s b.2.2.2.2.1 3 three_pos dvd_rfl
  replace aux_sym_3055 : w ≤ (S + 3) ^ c₁ := aux_sym_3055.trans (Nat.pow_le_pow_left (by omega) _)
  have G : ∃ (σ : aux_sym_3583 D.n ℝ → Fin (aux_decl_190 D + 1) → ℂ) (h : ∀ i, aux_sym_4509 D Γ 1 w (σ · i)), AuxStruct77 (aux_sym_8258 D Γ) (fun i => mk (h i)) w (S ^ c₂ * S) := by
    obtain ⟨A, a1, a2⟩ := fs D 3 w r z three_pos dvd_rfl aux_sym_6643 aux_sym_7014 aux_sym_619
    refine ⟨fun x => A *ᵥ z x, fun i => aux_iff_lem_1079.2 ⟨aux_sym_5526 Finset.univ fun j => (aux_sym_10006 D).smul_mem (aux_sym_7014 j).1 (A i j), fun γ q y m => ?_⟩,
      aux_sym_1573 L.1 aux_sym_6643 _ a1 (fun k f => a2 Γ Y k f L) fun k j f u v => (h2 D ι X Γ Y k j f s hn b L u v).trans (by gcongr <;> omega)⟩
    beta_reduce
    rw [show z (aux_sym_47 γ y) = D.aux_sym_9256 (aux_sym_364 D γ) y ^ w • z y from funext fun j => (aux_sym_7014 j).2 γ (L.1 q) y m, mulVec_smul]; rfl
  obtain ⟨e, he⟩ := aux_eq_lem_9672 s
  have en := he ▸ aux_le_lem_2449.trans hn
  rw [he] at G
  obtain ⟨σ, hσ, G⟩ := G
  have aux_sym_5270 : ∀ x c, x ≤ S → c ≤ c₄ + h_step_17870 → x ^ c ≤ w * S ^ (c₄ + h_step_17870) := fun x c u v =>
    (Nat.pow_le_pow_left u c).trans ((Nat.pow_le_pow_right (by omega) v).trans (Nat.le_mul_of_pos_left _ aux_sym_6643))
  obtain ⟨u₀, ⟨u1, y₁, aux_sym_2778, y2⟩, -, aux_sym_10939⟩ := h4 D ι X t s hn b E B _ (aux_sym_5270 _ _ (by omega) (by omega))
  replace u1 : aux_sym_4509 D Γ 1 _ u₀ := ⟨u1.1, fun γ g => u1.2 γ (L.1 g)⟩
  obtain ⟨𝓛, -, o⟩ := h0 D ι X t s hn b E Γ Y B L
  have H : AuxStruct153 (aux_sym_8258 D Γ) (aux_sym_4230 D Γ (aux_sym_816 ι y₀) t η B (B ^ (a₄ + h_step_17870))) (aux_sym_8154 D t B) (mk u1) (w * S ^ (c₄ + h_step_17870)) (S ^ a₃) := {
    mul := mem_of_complex_lem_37
    res := aux_mem_lem_1453 L.1
    mem := ⟨aux_mem_lem_710 u1, fun z => y2 (congrArg (aux_sym_5536 ⟨y₁, aux_sym_2778⟩) z)⟩
    aux_sym_4091 := fun j l g m z => by
      obtain ⟨g, a, rfl⟩ := aux_eq_lem_439 L.1 m
      exact Subtype.ext (funext fun y => h3 D ι X t s hn b E Γ Y j B g L (aux_sym_1492 _ _ (by omega) (by omega)) a
        (fun l y u v x => congrFun z ⟨(0, l, y), u, x.1.1, v⟩) y y.2)
    aux_sym_2027 := fun j l g m i => by
      haveI := (G.dim (w * S ^ (c₄ + h_step_17870) + (w * S ^ (c₄ + h_step_17870) + j))).1
      obtain ⟨z, aux_sym_7014, -⟩ := lin_indep_complex_eq_lem_4 L.1 (Module.finBasis ℂ (aux_sym_8258 D Γ (w * S ^ (c₄ + h_step_17870) + (w * S ^ (c₄ + h_step_17870) + j))))
      choose g' g1 g2 using m
      have aux_sym_2926 : ∀ x, ∃ (C : ℝ) (g'' : aux_sym_4940 D), C ≠ 0 ∧ (aux_sym_5356 D (aux_sym_816 ι y₀) t η Γ B (B ^ h_step_17870) _ g'' ∧ auxDef_5024 D t B _ g'' 1) ∧
          aux_sym_1168 D t B g'' = (C : ℂ) • (aux_sym_8154 D t B (mk u1) * g x) := fun x => by
        choose! C hC using fun (p : Fin 2 × 𝓛) (m : aux_sym_10258 D B (t p.1) p.2) =>
          (aux_sym_10939 Γ Y j _ 0 _ _ L m (aux_lem_10572 (g1 x) m (o _ _ m).1)).1
        obtain ⟨C', hC'⟩ := (Set.finite_range C).bddAbove
        have aux_sym_4982 := of_subgroup_complex_lem_22 (g1 x) u1
        have C0 : 0 < |C'| + 1 := by positivity
        refine ⟨(|C'| + 1)⁻¹, _, (inv_pos.2 C0).ne', ⟨of_subgroup_lem_17 (of_subgroup_complex_lem_4 aux_sym_4982 complex_of_subgroup_lem ((|C'| + 1)⁻¹ : ℝ))
          (Nat.pow_le_pow_right (aux_sym_1492 1 0 (by omega) (by omega)) (by omega)), fun i l m y a => ?_⟩, by
            rw [← g2]; simp only [sub_zero]; rfl⟩
        obtain ⟨-, ⟨γ, v1, v2⟩, v3⟩ := o i l m
        rw [norm_eq_of_complex_lem_25, sub_zero, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 C0).le, inv_mul_le_iff₀ C0,
          ← aux_eq_lem_3502 cn (L.1 v1) a.1 ((aux_sym_4982.1 i l m y a).2 γ v1)]
        linarith [hC (i, ⟨_, v2⟩) (v3 γ v1) _ (aux_mem_lem_43 (L.1 v1) a), hC' ⟨(i, ⟨_, v2⟩), rfl⟩, le_abs_self C']
      choose C g'' aux_sym_8407 aux_sym_6691 aux_sym_5404 using aux_sym_2926
      obtain ⟨a, a0, a1⟩ := h5 D ι X t s hn b E Γ Y B L _ _ _ z g'' (by have := aux_sym_5270 1 0 (by omega) (by omega); omega)
        (aux_sym_5270 _ _ (by omega) (by omega)) (aux_sym_1492 _ _ (by omega) (by omega)) aux_sym_7014 aux_sym_6691
      refine a0 (funext fun x => (mul_eq_zero.1 (Fintype.linearIndependent_iff.1 i (fun x => a x * C x) (funext fun p => ?_)
        x)).resolve_right (Complex.ofReal_ne_zero.2 (aux_sym_8407 x)))
      simp only [mul_smul, ← aux_sym_5404, Finset.sum_apply]
      exact a1 _ _ p.2.1 _ p.2.2 }
  have f1 : ∀ x y, 1 ≤ y → x ≤ y → x ^ (e + 1) ≤ y ^ n := fun x y u v => (Nat.pow_le_pow_left v _).trans (Nat.pow_le_pow_right u en)
  obtain ⟨K, P, φ, R, r1, r2, aux_sym_1252, aux_sym_8663, aux_sym_1726, aux_sym_9842, aux_sym_6830⟩ := mvpoly_poly_ne_zero_lem_7 G H (by positivity) (a := S ^ a₁) (lt_of_le_of_lt (Nat.mul_le_mul
    (Nat.mul_le_mul_right _ (Nat.factorial_le (by omega))) (f1 _ _ (Nat.succ_le_of_lt (by positivity)) (by gcongr))) (p1 S aux_sym_7370))
    ⟨f, hf, rfl⟩ rfl (le_trans (by
      have := (Nat.mul_le_mul aux_sym_3055 (Nat.mul_le_mul_right (S ^ a₁) (Nat.mul_le_mul (Nat.mul_le_mul_right (S ^ c₂ * S)
        (Nat.factorial_le en)) (f1 (2 * w) _ (Nat.succ_le_of_lt (by positivity)) (Nat.mul_le_mul_left 2 aux_sym_3055))))).trans (p2 S aux_sym_7370)
      have : k ≤ S := by omega
      unfold aux_sym_5581
      generalize w * (_ * S ^ a₁) = N at *
      gcongr) (aux_sym_838 S aux_sym_7370))
  obtain ⟨φ, f2, rfl⟩ := aux_eq_lem_439 L.1 aux_sym_8663
  obtain ⟨p, aux_sym_2616, aux_sym_7858⟩ := aux_eq_lem_439 L.1 (G.ev r2)
  have p0 : mk aux_sym_2616 ≠ 0 := fun z => aux_sym_1252 (G.ind _ _ r2 (aux_sym_7858.trans z))
  obtain ⟨u, aux_sym_9157, aux_sym_755⟩ := aux_sym_10745 aux_sym_9317 cn c ir L.1 (fun i => (aux_iff_lem_1079.1 (hσ i)).1) aux_sym_9842 aux_sym_6643 f2 aux_sym_2616
    (fun y m => (congrArg (aux_sym_5536 ⟨y, m⟩) aux_sym_7858).symm.trans (RingHom.congr_fun (aeval_eval_eq_of_complex_lem_2 hσ ⟨y, m⟩) P))
    (fun z => p0 (Subtype.ext (funext fun y => z y y.2))) fun y m => by
      have := congrArg (aux_sym_5536 ⟨y, m⟩).toRingHom aux_sym_6830
      rwa [Polynomial.hom_eval₂, aeval_eval_eq_of_complex_lem_2, map_zero, map_pow] at this
  obtain ⟨v, aux_sym_3991, aux_sym_6595⟩ := aux_eq_lem_439 L.1 (G.mul H.mem.1 (aux_mem_lem_710 aux_sym_2616))
  refine ⟨u, _, v, aux_sym_9157, r1.trans ((show _ ≤ S + 2 * S ^ a₃ by omega).trans ((Nat.le_self_pow (by omega) _).trans aux_sym_1323)),
    ⟨aux_sym_3991, by_contra fun z => mul_ne_zero H.mem.2 p0 (aux_sym_6595.trans (Subtype.ext (funext fun y => by_contra fun n => z ⟨y, y.2, n⟩)))⟩,
    fun i l m y a v0 => mul_left_cancel₀ v0 ?_⟩
  have aux_sym_8197 : u₀ y * p y = v y := congrArg (aux_sym_5536 ⟨y, a.1⟩) aux_sym_6595
  have h_step_33036 : u₀ y * (p y * f i l y - φ y) = 0 := congrFun (aux_sym_7858 ▸ aux_sym_1726) ⟨(i, l, y), m, a⟩
  rw [← aux_sym_8197]
  linear_combination -h_step_33036 - u₀ y * aux_sym_755 y a.1
end aux_sym_6671.aux_sym_6529.AuxNs5161

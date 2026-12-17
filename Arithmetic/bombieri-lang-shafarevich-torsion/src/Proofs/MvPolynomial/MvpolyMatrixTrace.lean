import Proofs.General.Card8
import Proofs.MvPolynomial.MvpolyMatrixTrace6
import Proofs.MvPolynomial.MvpolyMatrixSubmodule18
import Proofs.Matrix.MatrixDetSubmoduleEq8
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleLe2
import Proofs.MvPolynomial.MvpolyMatrixFinrank4
import Proofs.Matrix.MatrixDetTraceEq7
import Proofs.Matrix.MatrixTraceSubmoduleMem2
import Proofs.Matrix.MatrixSubmoduleLinearMap4
import Proofs.Matrix.MatrixSubmoduleLinearMapMem
set_option autoImplicit false
noncomputable section
section
open Matrix
namespace aux_sym_9078.aux_sym_6091
theorem aux_lem_9848 : submoduleLinIndepCardDef := by
  intro p _ R₀ hR hg₀
  refine ⟨2 * Fintype.card p ^ 2 + 4 * Fintype.card p + 1, (by
    have aux_sym_3389 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.aux_sym_8093 0 hg₀)
    refine aux_sym_3620.up (aux_sym_3620.aux_sym_302 (k := 0) hR ?_)
    repeat' first
      | with_reducible exact aux_sym_3389 _
      | with_reducible apply aux_sym_3620.Le.add
      | with_reducible apply aux_sym_3620.Le.mul
      | with_reducible apply aux_sym_3620.Le.pow
      | with_reducible apply aux_sym_3620.Le.aux_lem_357
      | with_reducible apply aux_sym_3620.Le.max
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_sym_145
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_decl_221
      | with_reducible apply aux_sym_3620.AuxNs1116.add
      | with_reducible apply aux_sym_3620.AuxNs1116.mul
      | with_reducible apply aux_sym_3620.AuxNs1116.pow
      | with_reducible apply aux_sym_3620.AuxNs1116.max
      | with_reducible apply aux_sym_3620.Le.card_lem_84
      | with_reducible apply aux_sym_3620.Le.card_lem_21
      | (apply aux_sym_3620.Le.aux_lem_283; decide)
      | (apply aux_sym_3620.AuxNs1116.aux_lem_283; norm_num; done)), fun B hB => ?_⟩
  set P := Fintype.card p with hP
  have hB1 : (1 : ℝ) ≤ B := by linarith
  have h_step_55255 : (P : ℝ) + 1 ≤ B ^ P := by
    have h1 : ((P + 1 : ℕ) : ℝ) ≤ ((2 ^ P : ℕ) : ℝ) := by exact_mod_cast Nat.lt_two_pow_self (n := P)
    push_cast at h1
    exact h1.trans (pow_le_pow_left₀ (by norm_num) hB P)
  have hfac : ∀ n ≤ P, (n.factorial : ℝ) ≤ B ^ (P * P) := fun n hn => by
    have h1 : (n.factorial : ℝ) ≤ (P : ℝ) ^ P := by
      exact_mod_cast (Nat.factorial_le hn).trans (Nat.factorial_le_pow P)
    calc (n.factorial : ℝ) ≤ (P : ℝ) ^ P := h1
      _ ≤ (B ^ P) ^ P := pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) P
      _ = B ^ (P * P) := by rw [← pow_mul]
  have hb1 : (1 : ℝ) ≤ (P : ℝ) * B ^ 2 + 1 := by
    have : (0 : ℝ) ≤ (P : ℝ) * B ^ 2 := by positivity
    linarith
  have aux_sym_5406 : ∀ n ≤ P, ((P : ℝ) * B ^ 2 + 1) ^ n ≤ B ^ (P * (P + 2)) := fun n hn => by
    have aux_sym_4104 : (1 : ℝ) ≤ B ^ 2 := one_le_pow₀ hB1
    have h1 : (P : ℝ) * B ^ 2 + 1 ≤ B ^ (P + 2) := by
      rw [pow_add]; nlinarith
    calc ((P : ℝ) * B ^ 2 + 1) ^ n ≤ ((P : ℝ) * B ^ 2 + 1) ^ P := pow_le_pow_right₀ hb1 hn
      _ ≤ (B ^ (P + 2)) ^ P := pow_le_pow_left₀ (by linarith) h1 P
      _ = B ^ (P * (P + 2)) := by rw [← pow_mul, mul_comm]
  constructor
  · intro n x hx hli t μ ht i
    have h_step_38524 : n ≤ P := by
      have := hli.fintype_card_le_finrank
      simpa [Module.finrank_fintype_fun_eq_card] using this
    have hp : Nonempty p := by
      rw [← Fintype.card_pos_iff, ← hP]; have := i.2; omega
    obtain ⟨a⟩ := hp
    have hμ : 0 ≤ μ := (abs_nonneg _).trans (ht a)
    have h := card_le_of_lin_indep_sum_lem B hB1 x hx hli t μ ht i
    have hn' : (n : ℝ) ≤ B ^ P := by
      have : (n : ℝ) ≤ P := by exact_mod_cast h_step_38524
      linarith
    have hP' : (P : ℝ) ≤ B ^ P := by linarith
    refine h.trans ?_
    calc ((n : ℝ) * (n.factorial * ((P : ℝ) * B ^ 2 + 1) ^ n)) * ((P : ℝ) * B * μ)
        ≤ (B ^ P * (B ^ (P * P) * B ^ (P * (P + 2)))) * (B ^ P * B * μ) := by
          gcongr
          · exact hfac n h_step_38524
          · exact aux_sym_5406 n h_step_38524
      _ = B ^ (2 * P ^ 2 + 4 * P + 1) * μ := by
          rw [← pow_succ, ← pow_add, ← pow_add, ← mul_assoc, ← pow_add]
          congr 2
          ring
  · intro s hs
    obtain ⟨Δ, hΔ, h_step_27241, h_step_22471⟩ := submodule_card_le_lem B hB1 s hs
    refine ⟨Δ, hΔ, h_step_27241.trans ?_, h_step_22471⟩
    calc (P.factorial : ℝ) * ((P : ℝ) * B ^ 2 + 1) ^ P ≤ B ^ (P * P) * B ^ (P * (P + 2)) :=
          mul_le_mul (hfac P le_rfl) (aux_sym_5406 P le_rfl) (by positivity) (by positivity)
      _ = B ^ (P * P + P * (P + 2)) := (pow_add _ _ _).symm
      _ ≤ B ^ (2 * P ^ 2 + 4 * P + 1) := pow_le_pow_right₀ hB1 (by nlinarith)
end aux_sym_9078.aux_sym_6091
end

section
namespace aux_sym_9078.aux_sym_6091
open Matrix Complex Filter Topology Metric
open aux_sym_9078.aux_sym_5475 (aux_sym_8611 complexDef_360 sym aux_sym_1184 aux_sym_7103 auxDef_2809 aux_sym_10930 aux_sym_2041 auxDef_13176 AuxNs473 aux_sym_953 aux_sym_5466 MvpolySubgroupComplexStruct6 AuxNs14 aux_sym_10288 AuxNs285)
open MvPolynomial (eval)
theorem aux_lem_30177 : auxDef_2938 → submoduleLinIndepCardDef → auxDef_5569 := by
  classical
  intro pos gram g R₀ hR hg₀
  let p := (aux_sym_6975 g × aux_sym_6975 g) × (aux_sym_6975 g × aux_sym_6975 g)
  have b₀ : Fintype.card p ≤ aux_sym_3620.E 1 R₀ := aux_sym_3620.aux_sym_10407 hR (aux_sym_3620.Le.card_lem_21 (aux_sym_3620.Le.aux_decl_256 hg₀))
  obtain ⟨c₀, b₁, hc₀⟩ := gram p _ (hR.E 1) b₀
  rw [aux_sym_3620.aux_eq_lem_9873] at b₁
  refine ⟨(Fintype.card p + 1) * Fintype.card p + 1 + c₀ + Fintype.card p, (by
    have aux_sym_3389 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.up (k := 2) b₀)
    have aux_sym_8407 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.up (k := 2) b₁)
    refine aux_sym_3620.up (aux_sym_3620.aux_sym_302 (k := 2) hR ?_)
    repeat' first
      | with_reducible exact aux_sym_3389 _
      | with_reducible exact aux_sym_8407 _
      | with_reducible apply aux_sym_3620.Le.add
      | with_reducible apply aux_sym_3620.Le.mul
      | with_reducible apply aux_sym_3620.Le.pow
      | with_reducible apply aux_sym_3620.Le.aux_lem_357
      | with_reducible apply aux_sym_3620.Le.max
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_sym_145
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_decl_221
      | with_reducible apply aux_sym_3620.AuxNs1116.add
      | with_reducible apply aux_sym_3620.AuxNs1116.mul
      | with_reducible apply aux_sym_3620.AuxNs1116.pow
      | with_reducible apply aux_sym_3620.AuxNs1116.max
      | with_reducible apply aux_sym_3620.Le.card_lem_84
      | with_reducible apply aux_sym_3620.Le.card_lem_21
      | (apply aux_sym_3620.Le.aux_lem_283; decide)
      | (apply aux_sym_3620.AuxNs1116.aux_lem_283; norm_num; done)), fun G _ y A K B hA hy hB hb => ?_⟩
  let u : aux_decl_822 g ℤ →+ (p → ℤ) := AddMonoidHom.mk' (fun z x => z x.1 x.2) fun _ _ => rfl
  let u' : (p → ℤ) →+ aux_decl_822 g ℤ := AddMonoidHom.mk' (fun z => Matrix.of fun a b => z (a, b)) fun _ _ => rfl
  have hu : ∀ z, u' (u z) = z := fun _ => rfl
  have hy' : auxDef_8998 fun γ => u (y γ) := by
    intro γ
    obtain ⟨M, hM⟩ := hy γ
    refine ⟨u.comp (M.comp u'), fun δ => ?_⟩
    simp only [AddMonoidHom.comp_apply, hu, hM, map_add, map_nsmul]
  obtain ⟨w, hw, hs⟩ := pos G p _ A K hA hy'
  set ℓ := ((K + 1) ^ Fintype.card p + 1) ^ Fintype.card p with hℓ
  have hB1 : (1 : ℝ) ≤ B := by linarith
  have hB' : 2 ≤ B ^ (ℓ + 1) := hB.trans (le_self_pow₀ hB1 (Nat.succ_ne_zero _))
  have h1 := fun s : Finset (Fin K) => (hc₀ _ hB').2 ((fun j => u (y (w j))) '' s) (by
    rintro _ ⟨j, _, rfl⟩ a
    have := hb _ _ (hw j) a.1 a.2
    rwa [Int.norm_eq_abs] at this)
  choose Δ h0 hle hΔ using h1
  refine ⟨∏ s ∈ Finset.univ.powersetCard (Fintype.card p), Δ s, Finset.prod_pos fun s _ => h0 s, ?_, ?_⟩
  · rw [Nat.cast_prod]
    refine le_trans (b := ∏ _s ∈ (Finset.univ : Finset (Fin K)).powersetCard (Fintype.card p), (B ^ (ℓ + 1)) ^ c₀)
      (by gcongr with s; exact hle s) ?_
    rw [Finset.prod_const, ← pow_mul, ← pow_mul, ← mul_assoc]
    refine pow_le_pow_right₀ hB1 (le_trans (Nat.mul_le_mul_left _ ?_) (aux_le_lem_6662 K _ c₀))
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact Nat.choose_le_pow _ _
  intro l hl hN φ
  by_cases hF : ∀ γ, {j | aux_sym_4569 l (φ (y (γ * w j)))}.ncard ≤ Fintype.card p
  · exact Or.inr ⟨w, fun γ => (hF γ).trans (Nat.le_add_left _ _)⟩
  left
  obtain ⟨γ, hγ⟩ := not_forall.1 hF
  rw [Set.ncard_eq_toFinset_card'] at hγ
  obtain ⟨s, hsub, hcard⟩ := Finset.exists_subset_card_eq (not_le.1 hγ).le
  obtain ⟨M, hM⟩ := hy γ
  intro δ a b
  let ψ : (p → ℤ) →+ ℤ := (AddMonoidHom.mk' (fun z : aux_decl_822 g ℤ => z a b) fun _ _ => rfl).comp
    (φ.comp ((AddMonoidHom.id _ + 4 • M).comp u'))
  have hψ : ∀ ε, ψ (u (y ε)) = φ (y (γ * ε)) a b := fun ε => by
    rw [hM]
    rfl
  have h2 := hΔ s (u (y (γ⁻¹ * δ))) (by rw [Set.image_image]; exact hs s hcard.ge _)
  have h3 : ∀ z ∈ Submodule.span ℤ ((fun j => u (y (w j))) '' s), (l : ℤ) ∣ ψ z := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨j, hj, rfl⟩ := hz
      rw [hψ]
      exact (Set.mem_toFinset.1 (hsub hj)) a b
    | zero => simp
    | add _ _ _ _ h h' => rw [map_add]; exact dvd_add h h'
    | smul r _ _ h => rw [map_zsmul]; exact Dvd.dvd.mul_left h r
  have h4 := h3 _ h2
  rw [map_zsmul, hψ, mul_inv_cancel_left, smul_eq_mul] at h4
  refine ((Nat.prime_iff_prime_int.1 hl).dvd_or_dvd h4).resolve_left fun h => hN ?_
  exact (Int.natCast_dvd_natCast.1 h).trans
    (Finset.dvd_prod_of_mem _ (Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hcard⟩))
end aux_sym_9078.aux_sym_6091
end

section
set_option linter.deprecated false
namespace aux_sym_9078.aux_sym_6091
open Matrix Complex Filter Topology Metric
open aux_sym_9078.aux_sym_5475 (aux_sym_8611 complexDef_360 sym aux_sym_1184 aux_sym_7103 auxDef_2809 aux_sym_10930 aux_sym_2041 auxDef_13176 AuxNs473 aux_sym_953 aux_sym_5466 MvpolySubgroupComplexStruct6 AuxNs14 aux_sym_10288 AuxNs285)
open MvPolynomial (eval)
variable {g : ℕ}
theorem aux_lem_8975 : auxDef_10135 → linIndepSubmonoidDef := by
  intro aux_sym_4751 g R₀ hR hg₀
  obtain ⟨hmul, aux_sym_3753, -⟩ := aux_sym_4751 g
  set N := Fintype.card (aux_sym_6975 g × aux_sym_6975 g) with hN
  refine ⟨Module.finrank ℝ (aux_decl_822 g ℝ) + 2 * (N + 2), (by
    have aux_sym_3389 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.aux_sym_8093 0 hg₀)
    refine aux_sym_3620.up (aux_sym_3620.aux_sym_302 (k := 0) hR ?_)
    rw [Module.finrank_matrix, Module.finrank_self, hN]
    repeat' first
      | with_reducible exact aux_sym_3389 _
      | with_reducible apply aux_sym_3620.Le.add
      | with_reducible apply aux_sym_3620.Le.mul
      | with_reducible apply aux_sym_3620.Le.pow
      | with_reducible apply aux_sym_3620.Le.aux_lem_357
      | with_reducible apply aux_sym_3620.Le.max
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_sym_145
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_decl_221
      | with_reducible apply aux_sym_3620.AuxNs1116.add
      | with_reducible apply aux_sym_3620.AuxNs1116.mul
      | with_reducible apply aux_sym_3620.AuxNs1116.pow
      | with_reducible apply aux_sym_3620.AuxNs1116.max
      | with_reducible apply aux_sym_3620.Le.card_lem_84
      | with_reducible apply aux_sym_3620.Le.card_lem_21
      | (apply aux_sym_3620.Le.aux_lem_283; decide)
      | (apply aux_sym_3620.AuxNs1116.aux_lem_283; norm_num; done)), fun G _ σ σ' A y B hB hy hA => ⟨?_, ?_⟩⟩
  · have hB1 : 1 ≤ B := by linarith
    have hNB : (N : ℝ) ≤ B ^ N :=
      (by exact_mod_cast Nat.lt_two_pow_self.le : (N : ℝ) ≤ 2 ^ N).trans (pow_le_pow_left₀ zero_le_two hB N)
    have h1 : aux_sym_5701 1 (1 : aux_decl_822 g ℤ) := fun i j => by
      rw [one_apply]
      split_ifs <;> simp
    have word : ∀ τ : G →* aux_sym_5458 g, (∀ a ∈ A, aux_sym_5701 B (τ a).1 ∧ aux_sym_5701 B (τ a)⁻¹.1) → ∀ k γ, AuxNs457 A k γ →
        aux_sym_5701 (B ^ ((N + 2) * k)) (auxDef_6169 (τ γ)) ∧ aux_sym_5701 (B ^ ((N + 2) * k)) (auxDef_6169 (τ γ)⁻¹) := by
      rintro τ hτ k _ ⟨L, hL, h_step_32148, rfl⟩
      suffices h : aux_sym_5701 (B ^ ((N + 2) * L.length)) (auxDef_6169 (τ L.prod)) ∧ aux_sym_5701 (B ^ ((N + 2) * L.length)) (auxDef_6169 (τ L.prod)⁻¹) by
        have := pow_le_pow_right₀ hB1 (Nat.mul_le_mul_left (N + 2) hL)
        exact ⟨of_matrix_lem_315 h.1 this, of_matrix_lem_315 h.2 this⟩
      clear hL
      induction L with
      | nil => simpa [aux_sym_3753] using h1
      | cons δ L ih =>
        obtain ⟨h2, h3⟩ := ih fun x hx => h_step_32148 x (List.mem_cons_of_mem _ hx)
        obtain ⟨h4, h5⟩ := hτ δ (h_step_32148 δ List.mem_cons_self)
        have aux_sym_10106 : N * (B ^ 2 * B ^ ((N + 2) * L.length)) ≤ B ^ ((N + 2) * (L.length + 1)) :=
          (mul_le_mul_of_nonneg_right hNB (by positivity)).trans_eq (by ring)
        rw [List.prod_cons, map_mul, _root_.mul_inv_rev, hmul, hmul, List.length_cons]
        exact ⟨of_matrix_lem_315 (card_of_matrix_lem (aux_lem_29775 h4 h5) h2) aux_sym_10106,
          of_matrix_lem_315 (card_of_matrix_lem h3 (aux_lem_29775 h5 (by rwa [inv_inv]))) (by rwa [mul_comm _ (B ^ 2)])⟩
    intro k γ hγ
    obtain ⟨h2, h3⟩ := word σ (fun a ha => ⟨(hA a ha).1, (hA a ha).2.1⟩) k γ hγ
    obtain ⟨-, h4⟩ := word σ' (fun a ha => (hA a ha).2.2) k γ hγ
    rw [← pow_mul]
    have h5 : B ^ ((N + 2) * k) ≤ B ^ ((Module.finrank ℝ (aux_decl_822 g ℝ) + 2 * (N + 2)) * (k + 1)) :=
      pow_le_pow_right₀ hB1 (Nat.mul_le_mul (by omega) (by omega))
    refine ⟨of_matrix_lem_315 (card_of_matrix_lem (card_of_matrix_lem h2 hy) h4) ?_, of_matrix_lem_315 h2 h5, of_matrix_lem_315 h3 h5⟩
    calc (N : ℝ) * (N * (B ^ ((N + 2) * k) * B) * B ^ ((N + 2) * k))
        ≤ B ^ N * (B ^ N * (B ^ ((N + 2) * k) * B) * B ^ ((N + 2) * k)) := by gcongr
      _ = B ^ (2 * (N + 2) * k + 2 * N + 1) := by ring
      _ ≤ _ := pow_le_pow_right₀ hB1 (by nlinarith [Nat.zero_le (Module.finrank ℝ (aux_decl_822 g ℝ) * (k + 1))])
  set o : G → aux_decl_822 g ℤ := fun γ => auxDef_6169 (σ γ) * y * auxDef_6169 (σ' γ)⁻¹ with ho
  have tmul : ∀ a b : aux_decl_822 g ℤ, aux_sym_7674 (a * b) = aux_sym_7674 a * aux_sym_7674 b := fun a b => Matrix.map_mul (f := Int.castRingHom ℝ)
  let U : ℕ → Submodule ℝ (aux_decl_822 g ℝ) := fun k => Submodule.span ℝ (Set.range fun γ : {γ // AuxNs457 A k γ} => aux_sym_7674 (o γ))
  have aux_sym_10673 : ∀ k m γ, k ≤ m → AuxNs457 A k γ → AuxNs457 A m γ := fun k m γ h ⟨L, h1, h2⟩ => ⟨L, h1.trans h, h2⟩
  obtain ⟨k, hk, hU⟩ := finrank_le_of_submodule_lem_19 U fun k => Submodule.span_mono (by
    rintro _ ⟨γ, rfl⟩
    exact ⟨⟨γ.1, aux_sym_10673 _ _ _ (Nat.le_succ k) γ.2⟩, rfl⟩)
  have aux_sym_5024 : ∀ a γ, aux_sym_7674 (o (a * γ)) = aux_sym_7674 (auxDef_6169 (σ a)) * aux_sym_7674 (o γ) * aux_sym_7674 (auxDef_6169 (σ' a)⁻¹) := fun a γ => by
    simp only [ho, map_mul, _root_.mul_inv_rev, hmul, tmul, Matrix.mul_assoc]
  have aux_sym_3246 : ∀ γ ∈ Submonoid.closure A, aux_sym_7674 (o γ) ∈ U k := fun γ hγ => by
    induction hγ using Submonoid.closure_induction_left with
    | one => exact Submodule.subset_span ⟨⟨1, [], Nat.zero_le _, by simp, rfl⟩, rfl⟩
    | mul_left a ha γ _ ih =>
      rw [aux_sym_5024]
      refine Submodule.span_le (p := (U k).comap ((LinearMap.mulRight ℝ (aux_sym_7674 (auxDef_6169 (σ' a)⁻¹))).comp
        (LinearMap.mulLeft ℝ (aux_sym_7674 (auxDef_6169 (σ a)))))) |>.2 ?_ ih
      rintro _ ⟨⟨_, L, h1, h2, rfl⟩, rfl⟩
      refine hU (Submodule.subset_span ⟨⟨a * L.prod, a :: L, by simpa using h1, ?_, List.prod_cons⟩, aux_sym_5024 _ _⟩)
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      exacts [ha, h2 x hx]
  obtain ⟨κ, a, -, aux_sym_2720, hli⟩ := exists_linearIndependent' ℝ fun γ : {γ // AuxNs457 A k γ} => aux_sym_7674 (o γ)
  have : Finite κ := hli.finite
  have : Fintype κ := Fintype.ofFinite κ
  have hc := hli.fintype_card_le_finrank
  let e := (Fintype.equivFin κ).symm
  refine ⟨_, fun i => (a (e i)).1, by omega, fun i => aux_sym_10673 _ _ _ (by omega) (a (e i)).2, hli.comp e e.injective,
    fun γ hγ => ?_⟩
  refine Submodule.span_mono ?_ (aux_sym_2720.symm.le (aux_sym_3246 γ hγ))
  rintro _ ⟨i, rfl⟩
  obtain ⟨i, rfl⟩ := e.surjective i
  exact ⟨_, ⟨i, rfl⟩, rfl⟩
end aux_sym_9078.aux_sym_6091
end

section
namespace aux_sym_9078.aux_sym_6091.G
open Matrix Complex Filter Topology Metric
open aux_sym_9078.aux_sym_5475 (aux_sym_8611 complexDef_360 sym aux_sym_1184 aux_sym_7103 auxDef_2809 aux_sym_10930 aux_sym_2041 auxDef_13176 AuxNs473 aux_sym_953 aux_sym_5466 MvpolySubgroupComplexStruct6 AuxNs14 aux_sym_10288 AuxNs285)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
theorem aux_lem_19852 : AuxNs382 → aux_sym_6390 → aux_sym_1764 → aux_sym_3740 → auxDef_10135 → traceDef_3 → auxDef_11482 := fun l1 _ aux_sym_3490 aux_sym_10256 _ t2 g R₀ hR hg₀ => by
  obtain ⟨-, -, t2⟩ := t2 g
  refine ⟨Fintype.card (aux_sym_6975 g × aux_sym_6975 g) + 1, (by
    have aux_sym_3389 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.aux_sym_8093 0 hg₀)
    refine aux_sym_3620.aux_le_lem_10282 (aux_sym_3620.aux_decl_526 (k := 0) hR ?_)
    repeat' first
      | with_reducible exact aux_sym_3389 _
      | with_reducible apply aux_sym_3620.Le.add
      | with_reducible apply aux_sym_3620.Le.mul
      | with_reducible apply aux_sym_3620.Le.pow
      | with_reducible apply aux_sym_3620.Le.aux_lem_357
      | with_reducible apply aux_sym_3620.Le.max
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_sym_145
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_decl_221
      | with_reducible apply aux_sym_3620.AuxNs1116.add
      | with_reducible apply aux_sym_3620.AuxNs1116.mul
      | with_reducible apply aux_sym_3620.AuxNs1116.pow
      | with_reducible apply aux_sym_3620.AuxNs1116.max
      | with_reducible apply aux_sym_3620.Le.card_lem_84
      | with_reducible apply aux_sym_3620.Le.card_lem_21
      | (apply aux_sym_3620.Le.aux_lem_283; decide)
      | (apply aux_sym_3620.AuxNs1116.aux_lem_283; norm_num; done)), le_add_of_nonneg_left (Nat.cast_nonneg _), fun 𝔩 τ N v hn hp => ?_⟩
  obtain ⟨H, hH, aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ := t2 τ hn.1
  obtain ⟨a1, -, -, -, -, aux_sym_1912⟩ := aux_sym_10256 g 𝔩 τ hn
  obtain ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087⟩ := aux_sym_1912 N v hp
  change ∀ Y, aux_sym_387 (aux_sym_7674 v) Y ∈ _ at aux_sym_8407
  change ∀ Y ∈ _, aux_sym_387 (aux_sym_7674 v) Y = _ at aux_sym_6691
  change ∀ Y Z, (aux_sym_387 (aux_sym_7674 v) Y * Z).trace = (Y * aux_sym_387 (aux_sym_7674 v) Z).trace at aux_sym_5404
  change ∀ Y, aux_sym_387 (aux_sym_7674 v) _ = _ * aux_sym_387 (aux_sym_7674 v) Y - aux_sym_387 (aux_sym_7674 v) Y * _ at aux_sym_9087
  change ∀ A B, aux_sym_5049 A ⬝ᵥ H *ᵥ aux_sym_5049 B = _ at aux_sym_4257
  have hN : (0 : ℝ) < N := by exact_mod_cast hp.1
  have aux_sym_6589 : aux_sym_7674 v * aux_sym_7674 v = (N : ℝ) • aux_sym_7674 v := aux_eq_lem_4365 fun Y => by rw [aux_lem_29827, aux_eq_lem_140, aux_sym_6691 _ (aux_sym_8407 Y)]
  have aux_sym_5952 := J_squared (Fin g) ℝ
  have k : ∀ Y ∈ aux_sym_4713 𝔩, ∀ B, aux_sym_5049 Y ⬝ᵥ H *ᵥ aux_sym_5049 B = (aux_sym_822 τ * Y * aux_sym_822 τ * B).trace := fun Y hY B => by
    have s : Yᵀ * J (Fin g) ℝ = -(J (Fin g) ℝ * Y) := eq_neg_of_add_eq_zero_left (aux_lem_9645 aux_sym_3490 hn.2.1 hY)
    have e : J (Fin g) ℝ * (-(J (Fin g) ℝ * Y) * aux_sym_822 τ * B * aux_sym_822 τ) = Y * aux_sym_822 τ * B * aux_sym_822 τ := by
      linear_combination (norm := noncomm_ring) -(aux_sym_5952 * Y * aux_sym_822 τ * B * aux_sym_822 τ)
    rw [aux_sym_4257, s, trace_mul_comm, e, trace_mul_comm]
    simp only [mul_assoc]
  have s1 : (aux_sym_7674 v)ᵀ * H * aux_sym_7674 v = (N : ℝ) • ((aux_sym_7674 v)ᵀ * H) := by
    refine Matrix.ext_iff_mulVec.2 fun y => dotProduct_eq _ _ fun x => ?_
    have e1 := k _ (aux_sym_8407 (aux_decl_215 x)) (aux_decl_215 y)
    have e2 := k _ (aux_sym_8407 (aux_decl_215 x)) (aux_sym_387 (aux_sym_7674 v) (aux_decl_215 y))
    rw [← aux_sym_5404, aux_sym_6691 _ (a1 _ (aux_sym_8407 (aux_decl_215 x))), smul_mul_assoc, trace_smul, ← e1] at e2
    change (aux_sym_7674 v *ᵥ x) ⬝ᵥ H *ᵥ (aux_sym_7674 v *ᵥ y) = _ • ((aux_sym_7674 v *ᵥ x) ⬝ᵥ H *ᵥ y) at e2
    rw [smul_mulVec, smul_dotProduct]
    simp only [← mulVec_mulVec, mulVec_transpose, ← dotProduct_mulVec]
    rw [dotProduct_comm, e2, dotProduct_comm]
  have hs : (aux_sym_7674 v)ᵀ * H = H * aux_sym_7674 v := by
    have := congrArg transpose s1
    simp only [transpose_mul, transpose_smul, transpose_transpose, eq_of_matrix_lem_736 hH.posSemidef, ← mul_assoc] at this
    exact smul_right_injective _ hN.ne' (s1.symm.trans this)
  obtain ⟨f1, f2⟩ := trace_card_le_of_matrix_lem_4 hH hN hs aux_sym_6589
  refine ⟨aux_eq_lem_4365 fun Y => ?_, fun y => ?_, fun B hB h => ?_, fun x hx => ((aux_sym_3490 g).2.2.1 𝔩 x).2 fun A hA => ?_,
    fun α h_step_24355 hc => ⟨hp.1, fun A => ?_⟩⟩
  · simp only [aux_eq_lem_13019, aux_eq_lem_4098, aux_lem_29827, aux_eq_lem_14541, aux_eq_zero_lem_1081, aux_sym_9087, sub_self]
  · rw [aux_sym_1323, aux_sym_1323]
    have : 0 ≤ (y * H⁻¹ * yᵀ * H).trace := by
      by_cases h0 : y = 0
      · simp [h0]
      · exact (aux_lem_13115 hH.inv hH h0).le
    nlinarith [f1 y, mul_nonneg (sq_nonneg (N : ℝ)) this]
  · refine aux_lem_804 (iff_of_matrix_lem_4.1 (f2 _ (aux_sym_1492 B h).1 (aux_sym_1492 B h).2)) ?_
    have : 0 ≤ N * B ^ 4 := by positivity
    nlinarith
  · have e := congrArg (fun z => aux_sym_387 z (toR A)) hx
    simp only [aux_eq_lem_13019, aux_eq_lem_4098, aux_lem_29827, aux_eq_lem_14541, aux_eq_zero_lem_1081, aux_sym_6691 _ (aux_sym_7332 hA), mul_smul_comm, smul_mul_assoc,
      ← smul_sub, sub_eq_zero] at e
    exact ((aux_sym_4713 𝔩).smul_mem_iff hN.ne').1 (e ▸ aux_sym_8407 _)
  · obtain ⟨c1, c2⟩ := hp.2 (aux_sym_387 (auxDef_6169 α⁻¹) A)
    have e : ∀ (β : aux_sym_5458 g) X, aux_sym_345 (aux_sym_387 (auxDef_6169 β) X) = auxDef_13176 ℚ β (aux_sym_345 X) := fun β X => by
      rw [aux_eq_lem_15436, aux_sym_2869, aux_sym_2869]; rfl
    rw [aux_lem_29827, aux_lem_29827, e]
    refine ⟨(aux_iff_lem_2104 hc _).1 c1, fun Y hY => ?_⟩
    have := c2 (auxDef_13176 ℚ α⁻¹ Y) ((aux_iff_lem_2104 hc _).2 (by rwa [aux_eq_lem_9726]))
    rw [← trace_eq_lem_71 α, aux_eq_lem_8543, aux_eq_lem_9542, aux_eq_lem_9726, e] at this
    rw [← this]
    congr 3
    conv_lhs => rw [← aux_eq_lem_9726 α (aux_sym_345 A)]
    simp only [auxDef_13176, mul_smul_comm, smul_mul_assoc]
end aux_sym_9078.aux_sym_6091.G
end

section
namespace aux_sym_9078.aux_sym_6091.G
open Matrix Complex Filter Topology Metric
open aux_sym_9078.aux_sym_5475 (aux_sym_8611 complexDef_360 sym aux_sym_1184 aux_sym_7103 auxDef_2809 aux_sym_10930 aux_sym_2041 auxDef_13176 AuxNs473 aux_sym_953 aux_sym_5466 MvpolySubgroupComplexStruct6 AuxNs14 aux_sym_10288 AuxNs285)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
theorem aux_lem_17404 : matrixDetTraceDef_10 → traceDef_3 → auxDef_6249 → linIndepDef_6 := fun aux_sym_6874 t2 aux_sym_9222 g R₀ hR hg₀ => by
  obtain ⟨-, -, t2⟩ := t2 g
  obtain ⟨_, -, aux_sym_9222⟩ := aux_sym_9222 g
  set P : ℕ := Fintype.card (aux_sym_6975 g × aux_sym_6975 g) with hP
  obtain ⟨c, e₁, hc⟩ := aux_sym_3620.aux_le_lem_373 ((P * P : ℕ) * 4 * ((P * P).factorial * ((P : ℝ) ^ 4 + 1) ^ (P * P))) (2 + 2 * (P * P))
  refine ⟨c, (by
    have aux_sym_3389 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.aux_sym_8093 0 hg₀)
    refine aux_sym_3620.up (aux_sym_3620.aux_sym_302 (k := 0) hR ?_)
    rw [e₁, hP]
    repeat' first
      | with_reducible exact aux_sym_3389 _
      | with_reducible apply aux_sym_3620.Le.add
      | with_reducible apply aux_sym_3620.Le.mul
      | with_reducible apply aux_sym_3620.Le.pow
      | with_reducible apply aux_sym_3620.Le.aux_lem_357
      | with_reducible apply aux_sym_3620.Le.max
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_sym_145
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_decl_221
      | with_reducible apply aux_sym_3620.AuxNs1116.add
      | with_reducible apply aux_sym_3620.AuxNs1116.mul
      | with_reducible apply aux_sym_3620.AuxNs1116.pow
      | with_reducible apply aux_sym_3620.AuxNs1116.max
      | with_reducible apply aux_sym_3620.Le.card_lem_84
      | with_reducible apply aux_sym_3620.Le.card_lem_21
      | (apply aux_sym_3620.Le.aux_lem_283; decide)
      | (apply aux_sym_3620.AuxNs1116.aux_lem_283; norm_num; done)), fun 𝔩 τ N v n x B hn hp hB hN hx li st => ?_⟩
  obtain ⟨H, hH, aux_sym_1323, -⟩ := t2 τ hn.1
  obtain ⟨d0, d1, -⟩ := aux_sym_9222 𝔩 τ N v hn hp
  let φ : Module.End ℝ (aux_decl_822 g ℝ) := LinearMap.mulRight ℝ (aux_sym_7674 v) - LinearMap.mulLeft ℝ (aux_sym_7674 v)
  have hφ : ∀ y, φ y = y * aux_sym_7674 v - aux_sym_7674 v * y := fun _ => rfl
  have hφ' : ∀ y, φ (aux_sym_7674 y) = aux_sym_7674 (y * v - v * y) := fun y => by rw [aux_eq_lem_15106, aux_eq_lem_1406, aux_eq_lem_1406, hφ]
  have cm : Commute (aux_sym_4596 (aux_sym_822 τ) (aux_sym_822 τ)) φ := by
    ext1 y
    rw [aux_eq_lem_13019] at d0
    simp only [Module.End.mul_apply, aux_eq_lem_13019, hφ]
    linear_combination (norm := noncomm_ring) y * d0 - d0 * y
  have hs : submoduleDef_133 (Set.range x) = Submodule.span ℝ (Set.range fun i => aux_sym_7674 (x i)) := by
    rw [submoduleDef_133, ← Set.range_comp]; rfl
  let aux_sym_10880 : Matrix (Fin n) (Fin n) ℤ := of fun i j => aux_sym_1120 (x i) (x j)
  let h_step_10951 : Matrix (Fin n) (Fin n) ℤ := of fun i j => aux_sym_1120 (x i * v - v * x i) (x j * v - v * x j)
  have := aux_sym_6874 _ (aux_sym_3452 (aux_sym_10314 g ℝ) (aux_sym_10314 g ℝ)) (auxDef_2845 (aux_sym_822 τ)) φ n (fun i => aux_sym_7674 (x i)) (4 * N ^ 2)
    ((Int.castRingHom ℝ).mapMatrix aux_sym_10880) ((Int.castRingHom ℝ).mapMatrix h_step_10951)
    (fun u w => (aux_sym_1323 u w).trans ((trace_eq_of_matrix_lem_20 (eq_of_matrix_lem_736 hH.inv.posSemidef) (eq_of_matrix_lem_736 hH.posSemidef) _ _).trans (aux_sym_1323 w u).symm))
    (fun u hu => (aux_lem_13115 hH.inv hH hu).trans_eq (aux_sym_1323 u u).symm)
    ((Commute.one_left φ).add_left (((cm.pow_left 2).mul_left
      ((cm.pow_left 2).add_left (Commute.ofNat_left 16 φ))).smul_left _)) d1 li
    (fun i => by
      have m := aux_mem_lem_1948 (Set.mem_range_self (f := x) i)
      rw [← hs]
      simp only [auxDef_2845, LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_apply, pow_two,
        Module.End.ofNat_apply, Module.End.one_apply]
      exact add_mem m (Submodule.smul_mem _ _ (st _ (st _ (add_mem (st _ (st _ m)) (nsmul_mem m _))))))
    (fun i j => ⟨aux_eq_lem_7327 _ _, by rw [hφ', hφ']; exact aux_eq_lem_7327 _ _⟩)
  rcases this with h | ⟨h1, h2⟩
  · refine Or.inl fun y hy => sub_eq_zero.1 ?_
    exact mem_of_submodule_linear_map_lem_4 φ ⊥ (by rintro _ ⟨i, rfl⟩; exact h i) y hy
  have e : (((Int.castRingHom ℝ).mapMatrix aux_sym_10880).adjugate * (Int.castRingHom ℝ).mapMatrix h_step_10951).trace =
      ((aux_sym_10880.adjugate * h_step_10951).trace : ℤ) := by
    rw [← RingHom.map_adjugate, ← map_mul]; simp [trace]
  rw [e] at h1 h2
  refine Or.inr ⟨(aux_sym_10880.adjugate * h_step_10951).trace.natAbs, Int.natAbs_pos.2 (by exact_mod_cast h1), ?_, fun l hl => ?_⟩
  · rw [Nat.cast_natAbs, Int.cast_abs]
    refine h2.trans (le_trans ?_ (hc B hB))
    have hn' : n ≤ P * P := by
      have := li.fintype_card_le_finrank
      rwa [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_fin] at this
    have hG : ∀ i j, |(Int.castRingHom ℝ).mapMatrix aux_sym_10880 i j| ≤ ((P : ℝ) ^ 4 + 1) * B ^ 2 := fun i j => by
      have := trace_card_le_of_matrix_lem_8 (aux_lem_9406 (aux_lem_9406 (aux_lem_9406 (iff_of_matrix_lem_4.2 (hx i)) aux_lem_2305) (of_matrix_lem_127 (iff_of_matrix_lem_4.2 (hx j)))) aux_lem_2305)
      refine ((congrArg abs (aux_eq_lem_7327 (x i) (x j))).trans_le this).trans ?_
      rw [← hP]; nlinarith [sq_nonneg B]
    have hd := Matrix.det_le (abv := AbsoluteValue.abs) hG
    rw [Fintype.card_fin, nsmul_eq_mul, AbsoluteValue.abs_apply] at hd
    have o : 1 ≤ ((P : ℝ) ^ 4 + 1) * B ^ 2 := by
      have : (0 : ℝ) ≤ (P : ℝ) ^ 4 := by positivity
      nlinarith [mul_nonneg this (sq_nonneg B)]
    calc _ ≤ ((P * P : ℕ) : ℝ) * (4 * B ^ 2) * ((P * P).factorial * (((P : ℝ) ^ 4 + 1) * B ^ 2) ^ (P * P)) := by
          gcongr
          refine hd.trans ?_
          gcongr
      _ = _ := by rw [mul_pow, ← pow_mul, pow_add]; ring
  · refine Int.natCast_dvd.1 (Finset.dvd_sum fun i _ => of_matrix_lem_354 _ (fun i j => ?_) i i)
    exact Finset.dvd_sum fun p _ => of_matrix_lem_129 (of_matrix_lem_129 (of_matrix_lem_129 (hl i) _) _) _ p p
end aux_sym_9078.aux_sym_6091.G
end

section
namespace aux_sym_9078.aux_sym_6091.G
open Matrix Complex Filter Topology Metric
open aux_sym_9078.aux_sym_5475 (aux_sym_8611 complexDef_360 sym aux_sym_1184 aux_sym_7103 auxDef_2809 aux_sym_10930 aux_sym_2041 auxDef_13176 AuxNs473 aux_sym_953 aux_sym_5466 MvpolySubgroupComplexStruct6 AuxNs14 aux_sym_10288 AuxNs285)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
theorem aux_le_lem_1129 (aux_sym_4680 : linIndepSubmonoidDef) (cg : linIndepDef_6) (g R₀ : ℕ) (hR : aux_sym_3620.aux_sym_6058 R₀) (hg₀ : g ≤ R₀) : ∃ c : ℕ, c ≤ aux_sym_3620.E 4 R₀ ∧
    ∀ (G : Type) [Group G] (σ σ' : G →* aux_sym_5458 g) (A : Set G)
    (y : aux_decl_822 g ℤ) (B : ℝ) (𝔥 : Lie g) τ N v, 2 ≤ B → aux_sym_5701 B y → AuxStruct242 σ A B → AuxStruct242 σ' A B → aux_sym_5787 𝔥 τ → AuxNs244 𝔥 N v →
    (N : ℝ) ≤ B → Stab (aux_sym_4596 (aux_sym_822 τ) (aux_sym_822 τ)) (aux_decl_638 σ σ' A y) → (∀ z ∈ submoduleDef_133 (aux_decl_638 σ σ' A y), z * aux_sym_7674 v = aux_sym_7674 v * z) ∨
      ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧ ∀ l, (∀ z ∈ aux_decl_638 σ σ' A y, aux_sym_4569 l (z * v - v * z)) → l ∣ m := by
  obtain ⟨c₁, b₁, aux_sym_4680⟩ := aux_sym_4680 g R₀ hR hg₀
  obtain ⟨c₂, b₂, cg⟩ := cg g R₀ hR hg₀
  refine ⟨(c₁ * (c₁ + 1) + 1) * c₂, (by
    have aux_sym_3389 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.up (k := 3) b₁)
    have aux_sym_8407 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.up (k := 3) b₂)
    refine aux_sym_3620.up (aux_sym_3620.aux_sym_302 (k := 3) hR ?_)
    repeat' first
      | with_reducible exact aux_sym_3389 _
      | with_reducible exact aux_sym_8407 _
      | with_reducible apply aux_sym_3620.Le.add
      | with_reducible apply aux_sym_3620.Le.mul
      | with_reducible apply aux_sym_3620.Le.pow
      | with_reducible apply aux_sym_3620.Le.aux_lem_357
      | with_reducible apply aux_sym_3620.Le.max
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_sym_145
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_decl_221
      | with_reducible apply aux_sym_3620.AuxNs1116.add
      | with_reducible apply aux_sym_3620.AuxNs1116.mul
      | with_reducible apply aux_sym_3620.AuxNs1116.pow
      | with_reducible apply aux_sym_3620.AuxNs1116.max
      | with_reducible apply aux_sym_3620.Le.card_lem_84
      | with_reducible apply aux_sym_3620.Le.card_lem_21
      | (apply aux_sym_3620.Le.aux_lem_283; decide)
      | (apply aux_sym_3620.AuxNs1116.aux_lem_283; norm_num; done)), fun G _ σ σ' A y B 𝔥 τ N v hB hy s s' hn hp hN st => ?_⟩
  obtain ⟨b, n, w, -, hw, li, sp⟩ := aux_sym_4680 G σ σ' A y B hB hy fun a ha => ⟨(s a ha).1, (s a ha).2, s' a ha⟩
  have sub : (Set.range fun i => auxDef_6169 (σ (w i)) * y * auxDef_6169 (σ' (w i))⁻¹) ⊆ aux_decl_638 σ σ' A y := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨L, -, h1, h2⟩ := hw i
    exact ⟨w i, h2 ▸ list_prod_mem fun a ha => Submonoid.subset_closure (h1 a ha), rfl⟩
  have e : submoduleDef_133 (Set.range fun i => auxDef_6169 (σ (w i)) * y * auxDef_6169 (σ' (w i))⁻¹) = submoduleDef_133 (aux_decl_638 σ σ' A y) :=
    le_antisymm (Submodule.span_mono (Set.image_mono sub))
      (mem_of_submodule_linear_map_lem_4 LinearMap.id _ (by rintro _ ⟨γ, h, rfl⟩; exact sp γ h))
  have := cg 𝔥 τ N v n _ (B ^ (c₁ * (c₁ + 1) + 1)) hn hp (hB.trans (aux_le_lem_10351 hB _)) (hN.trans (aux_le_lem_10351 hB _))
    (fun i => aux_lem_804 (b c₁ _ (hw i)).1 (by rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by omega))) li
    (by unfold Stab; rwa [e])
  rw [e, ← pow_mul] at this
  exact this.imp_right fun ⟨m, h1, h2, h3⟩ => ⟨m, h1, h2, fun l hl => h3 l fun i => hl _ (sub ⟨i, rfl⟩)⟩
theorem aux_lem_21099 : AuxNs382 → auxDef_10135 → linIndepSubmonoidDef → auxDef_6249 → linIndepDef_6 → submonoidDef_12 := fun l1 _ aux_sym_4680 aux_sym_9222 cg g R₀ hR hg₀ => by
  obtain ⟨c, b₁, rr⟩ := aux_le_lem_1129 aux_sym_4680 cg g R₀ hR hg₀
  obtain ⟨_, -, aux_sym_9222⟩ := aux_sym_9222 g
  refine ⟨c, b₁, fun G _ ρ 𝒯 A B T 𝔥 N v F gen hB sh hT h1 h2 h3 s hs hn hp hN => ?_⟩
  have top : ∀ γ, γ ∈ Submonoid.closure A := fun γ => gen ▸ Submonoid.mem_top γ
  set Λ := aux_decl_638 (ρ false) (ρ false) A (aux_decl_677 ((ρ false T).1 - 1))
  have hU : ∀ γ, ∀ x ∈ (submoduleDef_133 Λ).comap (aux_sym_5248 ℝ), auxDef_13176 ℝ (ρ false γ) x ∈ (submoduleDef_133 Λ).comap (aux_sym_5248 ℝ) := fun γ x hx => by
    change aux_decl_677 (_ : AuxNs196 g ℝ) ∈ submoduleDef_133 Λ
    rw [aux_eq_lem_11975]; exact aux_mem_lem_2444 (mem_of_submonoid_lem_4 (top γ)) _ hx
  refine (rr G _ _ A _ B 𝔥 _ N v hB hT sh sh hn hp hN (mem_of_submodule_linear_map_lem_4 _ _ fun z hz => ?_)).imp
    (fun h => ⟨_, aux_lem_7000 h3, fun γ => ?_, fun e => h1 ?_⟩) fun ⟨m, m1, aux_sym_1112, aux_sym_9946⟩ => ⟨m, m1, aux_sym_1112, fun l hl => aux_sym_9946 l ?_⟩
  · obtain ⟨Z, aux_sym_7014, aux_sym_619⟩ := F.split false
    have m := aux_mem_lem_1948 hz
    obtain ⟨γ, -, rfl⟩ := hz
    simp only [aux_eq_lem_11791, aux_eq_lem_15716, aux_eq_lem_103] at m ⊢
    have := aux_sym_619 _ hU s hs _ m
    have e := aux_sym_7014 (γ * T * γ⁻¹)
    have e' := aux_eq_lem_7315 (R := ℝ) (ρ false (γ * T * γ⁻¹))
    rw [aux_eq_lem_13019, ← aux_eq_lem_3405]
    change aux_decl_677 (_ : AuxNs196 g ℝ) ∈ submoduleDef_133 Λ at this
    convert this using 2
    unfold auxDef_13176 at e
    generalize aux_sym_2041 ℝ (ρ false (γ * T * γ⁻¹))⁻¹ = b at *
    generalize aux_sym_2041 ℝ (ρ false (γ * T * γ⁻¹)) = a at *
    linear_combination (norm := noncomm_ring) a * Z * e' - e * a
  · refine (aux_sym_9222 𝔥 _ N v hn hp).2.2.2.1 _ (sub_eq_zero.2 (h _ (hU γ _ ?_)))
    change aux_decl_677 (_ : AuxNs196 g ℝ) ∈ submoduleDef_133 Λ
    rw [← aux_eq_lem_15716]; exact aux_mem_lem_1948 aux_mem_lem_1661
  · have a3 := ((l1 g).1 _ hn.1).2.2.1
    have k := aux_lem_7000 h3
    have h2' := congrArg (Int.castRingHom ℝ).mapMatrix h2
    rw [map_mul, map_zero] at h2'
    have h0 : ((ρ false T).1 - 1).map (Int.cast : ℤ → ℝ) = 0 := by
      change Matrix.map _ (Int.cast : ℤ → ℝ) * Matrix.map _ (Int.cast : ℤ → ℝ) = 0 at h2'
      generalize ((ρ false T).1 - 1).map (Int.cast : ℤ → ℝ) = x at *
      by_contra h0
      have := aux_lem_13115 a3 PosDef.one (y := xᵀ) (by rwa [Ne, transpose_eq_zero])
      have z : xᵀ * aux_sym_9137 (s false) * xᵀᵀ * 1 = 0 := by
        unfold aux_sym_2941 at k
        rw [transpose_transpose, aux_sym_9137]
        linear_combination (norm := noncomm_ring) J (Fin g) ℝ * e * x + J (Fin g) ℝ * aux_sym_822 (s false) * h2'
          - k * aux_sym_822 (s false) * x
      rw [z] at this; simp at this
    refine Subtype.ext (sub_eq_zero.1 ?_)
    ext i j
    exact Int.cast_eq_zero.1 (congrFun (congrFun h0 i) j)
  · rintro _ ⟨γ, -, rfl⟩
    simpa only [aux_eq_lem_11791] using hl γ
theorem aux_lem_18134 : AuxNs382 → auxDef_10135 → linIndepSubmonoidDef → auxDef_6249 → linIndepDef_6 → auxDef_9844 → auxDef_1819 := fun l1 _ aux_sym_4680 aux_sym_9222 cg aux_sym_3081 g R₀ hR hg₀ => by
  obtain ⟨c, b₁, rr⟩ := aux_le_lem_1129 aux_sym_4680 cg g R₀ hR hg₀
  obtain ⟨_, -, aux_sym_9222⟩ := aux_sym_9222 g
  refine ⟨c, b₁, fun G _ ρ 𝒯 A B b 𝔥 N v F gen hB sh hb s hs hn hp hN ne => ?_⟩
  have st := of_submonoid_lem_3 (ρ := ρ) gen
  have aux_sym_6682 : Stab (aux_sym_4596 (aux_sym_822 b) (aux_sym_822 b)) (auxDef_12358 ρ A) := mem_of_submodule_linear_map_lem_4 _ _ (aux_mem_lem_561
    (by rw [aux_eq_lem_15978, aux_eq_lem_13019, mul_one, one_mul, sub_self]; exact zero_mem _)
    fun j a y hy ih => ((aux_sym_3081 g).2 G ρ 𝒯 F).2 false j _ (st j) _ hb y hy ih a)
  have aux_sym_9323 : Stab (aux_sym_4596 (aux_sym_822 (s false)) (aux_sym_822 (s false))) (auxDef_12358 ρ A) := fun y hy => by
    have := add_mem (F.key false false _ (st false) s hs _ hb y hy) (aux_sym_6682 y hy)
    rwa [aux_eq_lem_12910, LinearMap.sub_apply, sub_add_cancel] at this
  have s1 : AuxStruct242 (MonoidHom.fst (aux_sym_5458 g) (aux_sym_5458 g)) (aux_sym_10162 ρ A) B := by
    rintro _ ⟨j, a, ha, rfl⟩; simpa only [MonoidHom.coe_fst] using sh j a ha
  have s2 : AuxStruct242 (MonoidHom.snd (aux_sym_5458 g) (aux_sym_5458 g)) (aux_sym_10162 ρ A) B := by
    rintro _ ⟨j, a, ha, rfl⟩; simpa only [MonoidHom.coe_snd] using sh false a ha
  refine (rr _ _ _ _ 1 B 𝔥 _ N v hB (aux_lem_804 aux_lem_5066 (by linarith)) s1 s2 hn hp hN aux_sym_9323).imp
    (fun h => ⟨aux_sym_822 (s true) - aux_sym_822 (s false), aux_lem_8923 ((l1 g).1 _ (F.mem s hs _)).2.1 ((l1 g).1 _ hn.1).2.1,
      fun γ => ?_, fun e => ne (aux_eq_lem_5520 l1 (F.mem s hs _) hn.1 ?_)⟩)
    fun ⟨m, m1, aux_sym_1112, aux_sym_9946⟩ => ⟨m, m1, aux_sym_1112, fun l v' hl => aux_sym_9946 l (aux_mem_lem_1913 hl)⟩
  · refine (aux_sym_9222 𝔥 _ N v hn hp).2.2.2.1 _ (sub_eq_zero.2 (h _ ?_))
    rw [aux_eq_lem_11975]
    refine aux_mem_lem_2444 (st false γ) _ ?_
    have := F.key false true _ (st true) s hs _ hb _ (aux_mem_lem_1948 aux_mem_lem_1661)
    rwa [aux_eq_lem_15978, aux_eq_lem_13019, mul_one, one_mul, ← aux_eq_lem_11355, sub_sub_sub_cancel_right] at this
  · linear_combination (norm := noncomm_ring) e
end aux_sym_9078.aux_sym_6091.G
end

section
namespace aux_sym_9078.aux_sym_6091.G
open Matrix Complex Filter Topology Metric
open aux_sym_9078.aux_sym_5475 (aux_sym_8611 complexDef_360 sym aux_sym_1184 aux_sym_7103 auxDef_2809 aux_sym_10930 aux_sym_2041 auxDef_13176 AuxNs473 aux_sym_953 aux_sym_5466 MvpolySubgroupComplexStruct6 AuxNs14 aux_sym_10288 AuxNs285)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
theorem aux_lem_3543 (l1 : AuxNs382) (aux_sym_1247 : AuxNs459) (aux_sym_2187 : aux_sym_6390) (aux_sym_3490 : aux_sym_1764) (aux_sym_5791 : aux_sym_10759) (aux_sym_5655 : AuxNs5713) (aux_sym_9088 : AuxNs5361) (aux_sym_6849 : aux_sym_11004) (aux_sym_407 : submoduleDef_53) :
    auxDef_10884 := fun g R₀ hR hg₀ => by
  obtain ⟨c, b₁, aux_sym_407⟩ := aux_sym_407 g R₀ hR hg₀
  refine ⟨c, aux_sym_3620.up b₁, fun G _ ρ 𝒯 𝔥 h_step_36266 N F s hs τ hτ ha ⟨x, x1, aux_sym_9368, aux_sym_9616⟩ ha' hd hn => ?_⟩
  obtain ⟨𝔫, mem, aux_sym_9307⟩ := aux_sym_216 l1 aux_sym_1247 aux_sym_2187 aux_sym_3490 aux_sym_6849 F 𝔥.normalizer hs (aux_sym_7129 𝔥.le_normalizer ha.1.2.2)
  obtain ⟨𝔨, aux_sym_5336, aux_sym_5555, aux_sym_3657, aux_sym_9236⟩ := (aux_sym_5655 g 𝔫 _).1 (aux_sym_9307 s hs)
  have pf := ((aux_sym_5655 g 𝔨 _).2 aux_sym_5555).2.1
  have aux_sym_5952 := ((l1 g).1 _ hn.1).1
  have aux_sym_5420 : ∀ Y, Y ∈ aux_sym_19 (s false) ↔ aux_sym_822 (s false) * Y + Y * aux_sym_822 (s false) = 0 := fun Y => Iff.rfl
  have m1 : 𝔨 ≤ aux_decl_364 (s false) := aux_sym_5555.2 _ fun Y ⟨aux_sym_2778, y2⟩ => by
    have h_step_28263 := ((mem Y).1 (aux_sym_7129 aux_sym_5336 aux_sym_2778)).2 1
    rw [map_one, aux_sym_10022] at h_step_28263
    have aux_sym_9215 := aux_mem_lem_1350 (((aux_sym_3490 g).2.2.1 𝔥 Y).1 h_step_28263) _ ha.1.2.2
    have h_step_20990 := aux_mem_lem_1350 (x := aux_sym_822 (s false)) (U := aux_sym_4713 (aux_decl_364 (s false))) (fun A hA => by
      have := aux_mem_lem_1350 (x := toR A) (U := aux_sym_4713 (aux_decl_364 (s false))) (fun B hB => by
        have := aux_sym_7332 (ha.2 A hA B hB)
        rwa [aux_eq_lem_7875, aux_eq_lem_4133, aux_eq_lem_4133] at this) _ ha.1.2.2
      simpa only [neg_sub] using neg_mem this) _ aux_sym_9215
    have h_step_31393 := (aux_sym_5420 Y).1 y2
    refine ((aux_sym_4713 (aux_decl_364 (s false))).smul_mem_iff (show ((4 : ℕ) : ℝ) ≠ 0 by norm_num)).1 ?_
    rw [Nat.cast_smul_eq_nsmul]
    convert h_step_20990 using 1
    linear_combination (norm := noncomm_ring) aux_sym_5952 * Y + 3 * Y * aux_sym_5952 - 2 * h_step_31393 * aux_sym_822 (s false)
  obtain ⟨-, -, d1, d2, -⟩ := (aux_sym_9088 g _).2.1 h_step_36266 ha'.1
  have aux_sym_1112 : 𝔨 ≤ h_step_36266 := m1.trans (((aux_sym_3490 g).2.2.2.2 _ hn.1).2 _ ((d2 _).1 ((d1 _).2 hn)).2.2)
  have aux_sym_9946 : aux_decl_364 (τ false) ≤ 𝔫.normalizer :=
    ((aux_sym_3490 g).2.2.2.2 _ ha'.1.1).2 _ (((aux_sym_3490 g).2.2.1 𝔫 _).2 (aux_sym_9307 τ hτ).2.2)
  obtain ⟨N', n1, aux_sym_6544⟩ := aux_sym_407 h_step_36266 𝔨 _ N hn aux_sym_5555.1 aux_sym_1112 (fun y hy => (LieSubalgebra.mem_normalizer_iff _ _).2
    (aux_sym_211 pf (fun a h => aux_sym_9236 (aux_sym_211 pf (fun a h => aux_sym_9946 (ha'.2 y hy a (aux_sym_1112 h))) aux_sym_5336 a h)) le_rfl)) pf hd
  refine ⟨𝔨, N', fun h0 => aux_sym_9616 ?_, aux_sym_5555, m1, aux_sym_6544, by exact_mod_cast n1⟩
  have := (((aux_sym_5791 g 𝔫 _ (aux_sym_9307 s hs)).2.2.2.1 𝔨 aux_sym_5555.1).1.1 aux_sym_3657.symm.subset)
    ⟨aux_mem_lem_1350 (aux_sym_9307 s hs).2.2 x ((mem x).2 ⟨x1, aux_sym_9368⟩), (aux_sym_5420 _).2 (by linear_combination (norm := noncomm_ring) aux_sym_5952 * x - x * aux_sym_5952)⟩
  have z := mem_of_submodule_linear_map_lem_3 (𝔩 := 𝔨) LinearMap.id ⊥ (fun A hA => by
    rw [h0, LieSubalgebra.mem_bot] at hA
    rw [hA, Submodule.mem_bot]; ext; simp [toR]) _ this
  exact (sub_eq_zero.1 z).symm
end aux_sym_9078.aux_sym_6091.G
end

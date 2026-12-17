import Proofs.Matrix.MatrixTraceSubmoduleEq22
import Proofs.Matrix.MatrixMod34

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_532
open Matrix Finset aux_sym_6671.L
open W (aux_sym_816 aux_sym_1372 auxDef_2239 auxDef_194 aux_sym_11009 Pair matrixDef_334 aux_sym_8415 aux_sym_2678)
open aux_sym_10278 (aux_sym_3395 AuxNs2478 AuxStruct249 MatrixStruct4 aux_sym_9701 aux_sym_4416 AuxNs4985 AuxNs882)
open aux_sym_10278.A aux_sym_6529 aux_sym_6529.aux_sym_7990
open aux_sym_6529.AuxStruct26 hiding M

theorem aux_decl_348 {D H : AuxStruct54} {m : ℕ} {ρ : Fin D.n → aux_sym_5046 m ℚ} {ψ a : aux_sym_5046 m ℚ} {z : aux_sym_5046 m ℝ} {t : Fin 2 → aux_sym_5046 D.n ℚ} {e : Fin 2 → aux_sym_5046 m ℚ}
    {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {c : aux_sym_3583 D.n ℝ} (p : Pair D m ρ ψ a z t e) (u : aux_sym_8165 H D φ c) (inj : Function.Injective (aux_sym_3178 ρ))
    {q N : ℕ} (aux_sym_3759 : 0 < N) (aux_sym_3042 : 2 * m < q) (dq : ∀ k, q • up ℝ (ρ k) ∈ Λ m) (aux_sym_6987 : (aux_sym_9261 D.L ℤ).det ∣ q) (aux_sym_4711 : ∀ x ∈ Λ m, q • aux_sym_92 ψ x ∈ Λ m)
    {L : aux_sym_5046 D.n ℝ} (hL : aux_sym_10576 D.L L) (aux_sym_5243 : L * L = 1) {E F g w G v : aux_sym_5046 m ℝ} (cr : ∀ v, L *ᵥ v = v ↔ Commute E (aux_sym_3178 ρ v)) (aux_sym_8030 : Commute E (aux_sym_1372 a))
    (e1 : E * E = E) (e2 : aux_sym_92 ψ E = E) (aux_sym_7858 : q • E ∈ Λ m) (aux_sym_4970 : E * F = F) (fa : ∀ v, aux_sym_3178 ρ (aux_sym_4062 φ *ᵥ v) * F = 0 → v = 0) {x x' : aux_sym_3583 H.n ℝ}
    (hx : x ∈ H.X ∧ aux_sym_4062 φ *ᵥ x + c ∈ W.aux_sym_4831 D L) (hx' : x' ∈ H.X ∧ aux_sym_4062 φ *ᵥ x' + c ∈ W.aux_sym_4831 D L) (aux_sym_6886 : AuxNs30 ψ (aux_sym_3313 ρ z (aux_sym_4062 φ *ᵥ x + c)))
    (aux_sym_9936 : Commute (aux_sym_3313 ρ z (aux_sym_4062 φ *ᵥ x + c)) F) (eg : g = 1 + (q ^ 13 * N) • w) (hw : w ∈ Λ m) (g1 : aux_sym_92 ψ g * g = 1) (g2 : g * (1 - E) = 1 - E)
    (aux_sym_8244 : g * (aux_sym_3313 ρ z (aux_sym_4062 φ *ᵥ x + c) * E) = aux_sym_3313 ρ z (aux_sym_4062 φ *ᵥ x' + c) * E * g) (aux_sym_10862 : Commute F g) (h_step_37178 : G = 1 + (q ^ 4 * N) • v)
    (aux_sym_6589 : v ∈ Λ m) (aux_sym_10825 : aux_sym_92 ψ G * G = 1) (aG : Commute (aux_sym_1372 a) G) (G2 : G * F = g * F) (aux_sym_3197 : Commute F G) (aux_sym_7771 : Commute E G)
    (Gc : Commute G (aux_sym_3178 ρ c)) (aux_sym_8878 : ∀ x, G * aux_sym_3178 ρ x * aux_sym_92 ψ G ∈ LinearMap.range (aux_sym_3178 ρ))
    (aux_sym_2249 : ∀ x, G * aux_sym_3178 ρ (aux_sym_4062 φ *ᵥ x) * aux_sym_92 ψ G ∈ LinearMap.range (aux_sym_3178 ρ ∘ₗ (aux_sym_4062 φ).mulVecLin)) :
    ∃ γ ∈ D.aux_sym_5807 N, aux_sym_7426 ℝ γ * L = L * aux_sym_7426 ℝ γ ∧ aux_sym_47 γ '' ((aux_sym_4062 φ *ᵥ · + c) '' H.X) = (aux_sym_4062 φ *ᵥ · + c) '' H.X ∧
      aux_sym_47 γ (aux_sym_4062 φ *ᵥ x + c) = aux_sym_4062 φ *ᵥ x' + c ∧ ∀ y, L *ᵥ y = y → g * (aux_sym_3313 ρ z y * E) = aux_sym_3313 ρ z (aux_sym_47 γ y) * E * g := by
  have sk := aux_sym_5146 p
  have q0 : 0 < q := by omega
  obtain ⟨γ, cg, hm, hγ⟩ := eq_of_linear_map_lem_79 p inj q0 dq aux_sym_6987 aux_sym_4711 aux_sym_3759 aux_sym_6589 h_step_37178 aux_sym_10825 aux_sym_8878
  have i := mul_eq_one_comm.1 aux_sym_10825
  have aux_sym_6083 := aux_eq_lem_1077 p (g := aux_sym_7426 ℝ γ) ⟨sk.aux_sym_3790.2 aux_sym_10825, aG.symm, fun x => by rw [aux_eq_lem_11820, aux_eq_lem_11820, ← hγ, mul_assoc, aux_sym_10825, mul_one]⟩
  have gc : aux_sym_7426 ℝ γ *ᵥ c = c := inj (by rw [← hγ, Gc.eq, mul_assoc, i, mul_one])
  have k : ∀ v, ∃ w, aux_sym_4062 φ *ᵥ w = aux_sym_7426 ℝ γ *ᵥ aux_sym_4062 φ *ᵥ v := fun v => (aux_sym_2249 v).imp fun _ r => inj (r.trans (hγ _))
  have h_step_27324 : ∀ {y}, L *ᵥ y = y → Commute E (aux_sym_3313 ρ z y) := fun r => aux_lem_18619 p aux_sym_8030 ((cr _).1 r)
  have s := aux_sym_3303 sk g1 g2 e2
  have ex : aux_sym_7426 ℝ γ *ᵥ (aux_sym_4062 φ *ᵥ x + c) = aux_sym_4062 φ *ᵥ x' + c := by
    obtain ⟨y, r⟩ := k x
    have j := aux_sym_6083 (aux_sym_4062 φ *ᵥ x + c)
    rw [mulVec_add, gc, ← r] at j ⊢
    have : (aux_sym_3313 ρ z (aux_sym_4062 φ *ᵥ y + c) - aux_sym_3313 ρ z (aux_sym_4062 φ *ᵥ x' + c)) * F * G = 0 := by
      generalize aux_sym_3313 ρ z (aux_sym_4062 φ *ᵥ y + c) = J₁, aux_sym_3313 ρ z (aux_sym_4062 φ *ᵥ x' + c) = J', aux_sym_3313 ρ z (aux_sym_4062 φ *ᵥ x + c) = J at *
      linear_combination (norm := noncomm_ring) (J₁ - J') * aux_sym_3197.eq - j * F + G * aux_sym_9936.eq + G2 * J - g * aux_sym_9936.eq - g * J * aux_sym_4970 + aux_sym_8244 * F -
        J' * E * aux_sym_10862.eq + J' * aux_sym_4970 * g + J' * aux_sym_10862.eq - J' * G2
    rw [(IsUnit.of_mul_eq_one _ i).mul_left_eq_zero, aux_sym_3313, aux_sym_3313, add_sub_add_right_eq_sub, ← smul_sub, smul_mul_assoc, aux_eq_lem_11820, aux_eq_lem_11820, ← map_sub,
      add_sub_add_right_eq_sub, ← mulVec_sub, smul_eq_zero_iff_right two_ne_zero] at this
    rw [sub_eq_zero.1 (fa _ this)]
  have aux_sym_801 : G * E = g * E := by
    have j := aux_sym_6083 (aux_sym_4062 φ *ᵥ x + c)
    have b := h_step_27324 hx.2.2
    rw [ex] at j
    have l := aux_le_lem_2439 sk aux_sym_6886 e1 e2 (.one_right _) b.symm (.one_left _)
    have := aux_sym_4550 sk aux_sym_6886 b.symm (k' := aux_sym_92 ψ G * g * E) ((IsUnit.of_mul_eq_one _ i).mul_left_cancel (by
      generalize aux_sym_3313 ρ z (aux_sym_4062 φ *ᵥ x' + c) = J', aux_sym_3313 ρ z (aux_sym_4062 φ *ᵥ x + c) = J at *
      linear_combination (norm := noncomm_ring) j * aux_sym_92 ψ G * g * E + J' * i * g * E + J' * s - aux_sym_8244 - g * b.eq - i * g * E * J))
      (N := q * N) (by simp only [sk.mul, sk.aux_sym_4684, mul_assoc]; rw [← mul_assoc G, i, one_mul, ← mul_assoc _ g, g1, one_mul])
      (?_ : _ = _ • -(q • E * (q • aux_sym_92 ψ v * g + q ^ 10 • w) * q • E)) (neg_mem (mul_mem (mul_mem aux_sym_7858 (add_mem (mul_mem (aux_sym_4711 _ aux_sym_6589)
        (eg ▸ add_mem (one_mem _) (nsmul_mem hw _))) (nsmul_mem hw _))) aux_sym_7858)) (by
        simp only [one_mul, sk.aux_sym_62, trace_one, Fintype.card_fin] at l
        exact (mul_le_mul_of_nonneg_left l two_pos.le).trans_lt (by exact_mod_cast aux_sym_3042.trans_le (Nat.le_mul_of_pos_right _ aux_sym_3759)))
    · simpa only [← mul_assoc, i, one_mul] using congrArg (G * ·) this
    rw [h_step_37178, map_add, sk.aux_sym_62, add_mul, add_mul, one_mul, congrArg (· * E) eg, e2]
    simp only [map_nsmul, mul_add, add_mul, one_mul, smul_mul_assoc, mul_smul_comm, mul_assoc]
    module
  refine ⟨γ, aux_sym_10278.U.aux_lem_24660 hm hx.2.1 (ex ▸ hx'.2.1) cg, aux_eq_lem_11323 hm (aux_eq_lem_10532 γ).1 hL aux_sym_5243 fun v => ?_, u.aux_sym_81 hm (mulVec_injective_iff_isUnit.2
    (.of_mul_eq_one _ (aux_eq_lem_10532 γ).1)) k gc hx.1 hx'.1 ex, ex, fun y r => ?_⟩
  · rw [cr, cr, ← hγ, ← aux_sym_868 aux_sym_10825 (x := E) (y := aux_sym_3178 ρ v), ← aux_sym_7771.eq, mul_assoc E, i, mul_one]
  rw [← (h_step_27324 r).eq, ← mul_assoc, ← aux_sym_801, mul_assoc, (h_step_27324 r).eq, ← mul_assoc, aux_sym_6083, mul_assoc, aux_sym_801, s, mul_assoc]
  rfl

theorem aux_le_lem_1678 {k n X m m' C aux_sym_572 r1 r2 aux_sym_1252 aux_sym_1726 aux_sym_9842 aux_sym_6830 aux_sym_10713 : ℕ} {aux_sym_8663 : Fin k → ℕ} (hn : k ≤ n) (aux_sym_6281 : m ≤ m') (C0 : 0 < C) (h_step_25513 : 0 < aux_sym_572)
    (aux_sym_8407 : 0 < r1 ∧ r1 ≤ X) (aux_sym_6691 : 0 < r2 ∧ r2 ≤ X) (aux_sym_5404 : 0 < aux_sym_1252 ∧ aux_sym_1252 ≤ X) (aux_sym_9087 : ∀ k, 0 < aux_sym_8663 k ∧ aux_sym_8663 k ≤ X) (aux_sym_7089 : 0 < aux_sym_1726 ∧ aux_sym_1726 ≤ X)
    (aux_sym_4226 : 0 < aux_sym_9842 ∧ aux_sym_9842 ≤ X) (aux_sym_3940 : 0 < aux_sym_6830 ∧ aux_sym_6830 ≤ 1 * (X * X)) (h_step_40029 : 0 < aux_sym_10713 ∧ aux_sym_10713 ≤ X) : ∃ q, 0 < q ∧
    q ≤ (X + 2) ^ ((C + aux_sym_572 + 2 * m' + 2 + 2) * (n + 9)) ∧ ∀ i, Sum.elim aux_sym_8663 ![r1, r2, aux_sym_1252, aux_sym_572 * aux_sym_1726, aux_sym_9842, aux_sym_6830, aux_sym_10713, 2 * X + 2 * m + 1, C] i ∣ q := by
  generalize hK : C + aux_sym_572 + 2 * m' + 2 = K
  have l : 2 * X + 2 ≤ (X + 2) ^ 2 ∧ X * X ≤ (X + 2) ^ 2 := ⟨by nlinarith, by nlinarith⟩
  generalize hT : (X + 2) ^ 2 = T at l
  have l' : T ≤ K * T := Nat.le_mul_of_pos_left _ (by omega)
  have aux_sym_768 : ∀ {r}, 0 < r ∧ r ≤ X → 0 < r ∧ r ≤ K * T := fun k => ⟨k.1, by omega⟩
  refine (aux_sym_828 (T := K * T) _ (Sum.forall.2 ⟨fun k => aux_sym_768 (aux_sym_9087 k), ?_⟩)).imp fun q h => ⟨h.1, h.2.1.trans ?_, h.2.2⟩
  · simp only [Sum.elim_inr, Fin.forall_fin_succ, cons_val_zero, cons_val_succ, IsEmpty.forall_iff, and_true]
    exact ⟨aux_sym_768 aux_sym_8407, aux_sym_768 aux_sym_6691, aux_sym_768 aux_sym_5404, ⟨mul_pos h_step_25513 aux_sym_7089.1, Nat.mul_le_mul (by omega) (by omega)⟩, aux_sym_768 aux_sym_4226, ⟨aux_sym_3940.1, by omega⟩, aux_sym_768 h_step_40029,
      ⟨by omega, (by omega : _ ≤ K + T).trans (Nat.add_le_mul (by omega) (by omega))⟩, C0, (by omega : C ≤ K).trans
        (Nat.le_mul_of_pos_right _ (by omega))⟩
  rw [pow_mul]
  exact pow_le_pow (by rw [pow_add, hT]; exact Nat.mul_le_mul_right _ (aux_le_lem_10351 K X)) (Nat.one_le_pow _ _ (by omega)) (by simpa using hn)

set_option maxHeartbeats 1000000 in
theorem aux_lem_17998 (pos : auxDef_2938) (ld : auxDef_8314) : auxDef_9314 := by
  intro D₀ m₀ ρ₀ h_step_36782 a₀ z₀ y₀ t₀ e₀ i H₀ φ₀ c₀ y' s₀ j H₁ φ₁ c₁ e₁ d₀ σ₀ cut σ₁ aux_sym_2758 hc U n
  have p₀ := d₀.pair.1
  have U₀ := (aux_sym_8738 σ₀).comp (aux_sym_8738 σ₁)
  obtain ⟨y₁, -, hy₁⟩ := σ₁.aux_sym_4418.superset ⟨cut.aux_sym_10990.2.2.2, (cut.inv j).2.2.2⟩
  obtain ⟨⟨Ψ, f⟩, hS, iso, fa⟩ := aux_sym_10730 d₀ (pos _ _ _ _ _ _ _ _ _ d₀) (aux_sym_8738 σ₀) (σ₀.aux_sym_4418.subset ⟨y', cut.aux_sym_10990.2.2.2, rfl⟩).1 hc U
  obtain ⟨c, c0, core⟩ := submodule_lt_lem f hS
  obtain ⟨_, _, ld⟩ := ld H₀ (s₀ j) H₁ φ₁ c₁ cut.aux_sym_10990.1 (cut.inv j).1 (cut.inv j).2.1 σ₁ n
  obtain ⟨aux_sym_572, h_step_25513, hda⟩ := aux_sym_713 fun i : Fin m₀ × Fin m₀ => a₀ i.1 i.2
  have aux_sym_5273 := f.le.2.1
  have aux_sym_2158 : e₀ i ∈ Subalgebra.centralizer ℚ (aux_sym_4881 ρ₀ a₀ (φ₀ * φ₁)) := Set.forall_mem_insert.2 ⟨(p₀.inv i).2.2.2.2.2.1,
    Set.forall_mem_range.2 fun k => ((p₀.inv i).2.2.2.2.2.2 _).1 (by rw [mulVec_mulVec, ← Matrix.mul_assoc, aux_eq_lem_11312 σ₀])⟩
  refine ⟨(c.factorial + aux_sym_572 + 2 * (m₀ * n) + 2 + 2) * (n + 9) * 2 * c * 13, ?_⟩
  rintro D ι X t m ρ ψ a z e q₁ α l e' H φ ι' s l' hn aux_sym_10091 ex R ⟨aux_sym_6518, hκ, hm⟩ ⟨h_step_24263, h_step_50890, -⟩ hl ⟨A, aux_sym_966, eA⟩ de σ h_step_7180 hφ h_step_42661 ex' ⟨β, h_step_11483, hβ⟩
  have p := R.pair.1
  have sk := aux_sym_5146 p
  obtain ⟨H', φ', ι'', σ', -, hφ', h_step_45195, -⟩ := ld H ι' X (s j) X β l' σ.hom.1 (σ.hom.2.1.ge.trans ((rank_le_height φ).trans hn)) h_step_42661
    (fun _ => ex' j) h_step_11483 hβ
  have U' := (aux_sym_8738 σ).comp (aux_sym_8738 σ')
  obtain ⟨h, aux_sym_6347, A', aux_sym_2864, hh, aux_sym_10311⟩ := aux_decl_159 p (aux_sym_8738 σ) _ h_step_11483.2.1
  have aux_sym_8911 := aux_lem_264 aux_sym_2864 aux_sym_966
  have aux_sym_801 : A * up ℝ (e i) * aux_sym_92 ψ A = up ℝ e' := (congrArg (· * _) eA.symm).trans (by rw [mul_assoc, (aux_eq_lem_16116 p aux_sym_966).2.1, mul_one]; rfl)
  have cr := aux_sym_801 ▸ aux_sym_1002 p h_step_24263 hl aux_sym_966
  have aux_sym_2723 : A' * A * up ℝ (e i) * aux_sym_92 ψ (A' * A) = up ℝ e' := by
    rw [sk.mul, mul_assoc A', mul_assoc A', ← mul_assoc _ (aux_sym_92 ψ A), aux_sym_801, ← mul_assoc,
      ← (aux_sym_10311 _ fun v => (cr _).1 (by rw [mulVec_mulVec, ← aux_eq_lem_15563, aux_eq_lem_11312 σ])).eq, mul_assoc, (aux_eq_lem_16116 p aux_sym_2864).2.1, mul_one]
  generalize A' * A = P at aux_sym_8911 aux_sym_2723
  obtain ⟨aux_sym_918, aux_sym_3199, aux_sym_7320⟩ := aux_eq_lem_16116 p aux_sym_8911
  obtain ⟨κ, aux_sym_5653, aux_sym_4640⟩ : ∃ κ : aux_sym_5046 m₀ ℚ →ₗ[ℚ] aux_sym_5046 m ℚ, (∀ x, Commute a (κ x)) ∧ ∀ {x} (r : x ∈ B a₀), κ x = aux_sym_6518 ⟨x, hS.le r⟩ := by
    obtain ⟨pr, r⟩ := (Algebra.adjoin ℚ (insert a₀ (Set.range ρ₀))).val.toLinearMap.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.2 Subtype.val_injective)
    exact ⟨aux_sym_6518.toLinearMap ∘ₗ pr, fun x => (hκ _).1.symm, fun k => congrArg aux_sym_6518 (LinearMap.congr_fun r ⟨_, hS.le k⟩)⟩
  have aux_sym_5336 : κ 1 = 1 := (aux_sym_4640 (one_mem _)).trans (map_one aux_sym_6518)
  have km : ∀ {x y}, x ∈ B a₀ → y ∈ B a₀ → κ (x * y) = κ x * κ y := fun r s => by rw [aux_sym_4640 r, aux_sym_4640 s, aux_sym_4640 (mul_mem r s), ← map_mul]; rfl
  have aux_sym_1211 : ∀ {x}, x ∈ B a₀ → κ (aux_sym_92 h_step_36782 x) = aux_sym_92 ψ (κ x) := fun r => by
    rw [aux_sym_4640 r, aux_sym_4640 (f.fx.sk.aux_sym_1126 f.fx.as r)]
    exact (sk.iff.2 ((hκ _).2.2.2.2.1 _ (f.fx.sk.iff.1 rfl))).symm
  have h_step_42327 : ∀ v, κ (aux_sym_6863 ρ₀ v) = aux_sym_6863 ρ (ι *ᵥ v) := LinearMap.congr_fun (f := κ ∘ₗ aux_sym_6863 ρ₀) (g := aux_sym_6863 ρ ∘ₗ ι.mulVecLin)
    ((Pi.basisFun ℚ _).ext fun k => by
      simpa only [Pi.basisFun_apply, LinearMap.comp_apply, mulVecLin_apply, mulVec_single_one] using!
        (aux_sym_4640 (aux_sym_9753 p₀ _)).trans ((hκ _).2.2.1 k (aux_eq_lem_8227 k)))
  have aux_sym_2081 : a₀ ∈ B a₀ := Commute.refl a₀
  obtain ⟨θ, hθ⟩ : ∃ θ : aux_sym_5046 m₀ ℚ → aux_sym_5046 m ℝ, ∀ x, P * up ℝ (κ x) * aux_sym_92 ψ P = θ x := ⟨_, fun _ => rfl⟩
  have h_step_38244 : ∀ v, θ (aux_sym_6863 ρ₀ v) = aux_sym_3178 ρ (h *ᵥ aux_sym_4062 (α * ι) *ᵥ aux_sym_8218 v) := fun v => by
    rw [← hθ, h_step_42327, aux_lem_31049, aux_sym_7320, aux_eq_lem_15563, ← eq_of_matrix_lem_481, ← mulVec_mulVec, ← mulVec_mulVec]; rfl
  have h_step_23852 : ∀ {x y}, x ∈ B a₀ → y ∈ B a₀ → θ (x * y) = θ x * θ y := fun r s => by
    simp only [← hθ, km r s, map_mul, mul_assoc]; rw [← mul_assoc _ P, aux_sym_918, one_mul]
  have h_step_10021 : ∀ {x y}, x ∈ B a₀ → y ∈ B a₀ → Commute x y → Commute (θ x) (θ y) := fun r s k =>
    (h_step_23852 r s).symm.trans ((congrArg θ k).trans (h_step_23852 s r))
  have da' : aux_sym_92 ψ (up ℝ a) = -up ℝ a := by rw [aux_eq_lem_3455, aux_eq_lem_13211 p, map_neg]
  have aux_sym_7430 : Commute (up ℝ a) P := aux_sym_8911.2.1.symm
  have h_step_43632 : ∀ x, Commute (up ℝ a) (θ x) := fun x => hθ x ▸ (aux_sym_7430.mul_right ((aux_sym_5653 x).map (up ℝ))).mul_right (sk.aux_sym_1126 da' aux_sym_7430)
  have h_step_36460 : ∀ {x}, x ∈ B a₀ → aux_sym_92 h_step_36782 x = x → aux_sym_92 ψ (θ x) = θ x := fun r s => by
    rw [← hθ, sk.mul, sk.mul, sk.aux_sym_4684, aux_eq_lem_3455, ← aux_sym_1211 r, s, ← mul_assoc]
  have h_step_23773 : θ (e₀ i) = up ℝ e' := by rw [← hθ, aux_sym_4640 (aux_sym_5273 aux_sym_2158), (hκ _).2.2.2.1 i rfl, aux_sym_2723]
  have aux_sym_5940 : ∀ v, h *ᵥ aux_sym_4062 (α * ι) *ᵥ aux_sym_4062 φ₀ *ᵥ v = aux_sym_4062 φ *ᵥ aux_sym_4062 (β * ι') *ᵥ v := fun v => by
    rw [aux_sym_192 (show _ = aux_sym_4062 φ * aux_sym_4062 ι' by rw [← aux_eq_lem_15563, ← hφ, aux_eq_lem_15563]), aux_sym_192 hh, aux_eq_lem_15563, ← mulVec_mulVec]; rfl
  have h_step_17050 : ∀ v, h *ᵥ aux_sym_4062 (α * ι) *ᵥ aux_sym_4062 (φ₀ * φ₁) *ᵥ v = aux_sym_4062 (φ * φ') *ᵥ aux_sym_4062 ι'' *ᵥ v := fun v => by
    rw [aux_eq_lem_15563 φ₀, ← mulVec_mulVec, aux_sym_5940, aux_sym_192 (show aux_sym_4062 (β * ι') * _ = aux_sym_4062 φ' * aux_sym_4062 ι'' by rw [← aux_eq_lem_15563, ← hφ', aux_eq_lem_15563]), aux_eq_lem_15563, ← mulVec_mulVec]
  have aux_sym_2903 : ∀ {G G'} {W : Submodule ℝ (aux_sym_5046 m ℝ)}, Commute (up ℝ a) G → (∀ y ∈ W, up ℝ a * up ℝ a * y ∈ W) →
      ∀ y ∈ W.comap (LinearMap.mulLeftRight ℝ (G, G')), up ℝ a * up ℝ a * y ∈ W.comap (LinearMap.mulLeftRight ℝ (G, G')) :=
    fun r k y s => by simpa only [Submodule.mem_comap, LinearMap.mulLeftRight_apply, ← mul_assoc, (r.mul_left r).eq] using k _ s
  have aux_sym_10948 : ∀ {x}, Commute (up ℝ a) x → ∀ y ∈ (aux_sym_5368 x).toSubmodule, up ℝ a * up ℝ a * y ∈ (aux_sym_5368 x).toSubmodule :=
    fun r y s => (r.symm.mul_right r.symm).mul_right s
  have aux_sym_7960 : ∀ W : Submodule ℝ (aux_sym_5046 m ℝ), (∀ y ∈ W, up ℝ a * up ℝ a * y ∈ W) → (∀ x, θ (aux_sym_6863 ρ₀ x) ∈ W) → ∀ v, aux_sym_3178 ρ v ∈ W := fun W k r v => by
    have := mem_of_matrix_submodule_lem_5 p (aux_sym_1800 R.cut.1) aux_sym_10091 (aux_sym_2903 (G' := aux_sym_92 ψ P) aux_sym_7430 k) (fun x => by
      simpa only [aux_eq_lem_4667, one_mulVec, ← hθ, h_step_42327, aux_lem_31049, eq_of_matrix_lem_481] using! r x) ((h * aux_sym_1372 α)⁻¹ *ᵥ v)
    rwa [Submodule.mem_comap, LinearMap.mulLeftRight_apply, aux_sym_7320, aux_eq_lem_4667, one_mulVec, mulVec_mulVec,
      mul_nonsing_inv _ (aux_sym_2952 (aux_mem_lem_2090 aux_sym_6347 h_step_50890)).1.1, one_mulVec] at this
  have aux_sym_5444 : ∀ W : Submodule ℝ (aux_sym_5046 m ℝ), (∀ y ∈ W, up ℝ a * up ℝ a * y ∈ W) → (∀ x, θ (aux_sym_6863 ρ₀ ((φ₀ * φ₁) *ᵥ x)) ∈ W) →
      ∀ v, aux_sym_3178 ρ (aux_sym_4062 (φ * φ') *ᵥ v) ∈ W := fun W k r => mem_of_matrix_submodule_lem_5 p U' h_step_45195 k fun x => by simpa only [h_step_38244, ← eq_of_matrix_lem_481, h_step_17050] using r x
  obtain ⟨r1, aux_sym_8407, aux_sym_7014⟩ := aux_sym_9322 R.den.2.1
  obtain ⟨r2, aux_sym_6691, aux_sym_619⟩ := aux_sym_9322 R.den.2.2.1
  obtain ⟨aux_sym_1252, aux_sym_5404, aux_sym_2634⟩ := aux_sym_9322 de
  choose aux_sym_8663 aux_sym_9087 aux_sym_6603 using fun k => aux_sym_9322 (R.den.1 k)
  obtain ⟨aux_sym_1726, aux_sym_7089, h_step_14060⟩ := aux_sym_9322 ((hκ ⟨_, hS.le (nsmul_mem aux_sym_2081 aux_sym_572)⟩).2.1 ⟨1, one_pos, le_rfl, fun i j => (hda (i, j)).elim fun w r =>
    (congrArg Rat.den r).dvd⟩)
  obtain ⟨aux_sym_9842, aux_sym_4226, h_step_36088⟩ := aux_sym_9322 aux_sym_10091.1
  obtain ⟨aux_sym_6830, aux_sym_3940, h_step_43116⟩ := aux_sym_9322 (aux_lem_296 h_step_7180 (aux_lem_296 h_step_11483.2.2 h_step_42661.1))
  have aux_sym_6281 : m ≤ m₀ * n := (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero fun z => d₀.cut.aux_sym_10990.1.1 (funext fun i =>
    (Fin.cast z i).elim0))).trans (hm.trans_le (Nat.mul_le_mul_left _ hn))
  have h_step_40029 : 0 < (aux_sym_9261 D.L ℤ).det.natAbs ∧ (aux_sym_9261 D.L ℤ).det.natAbs ≤ X := ⟨Int.natAbs_pos.2 fun z => det_ne_zero_lem_7 (R := ℚ) D.mem (by
    rw [aux_sym_5119, ← Int.cast_det, z, Int.cast_zero]), by have := R.cut.2.2.1; rw [Int.abs_eq_natAbs] at this; exact_mod_cast this⟩
  obtain ⟨q, q0, aux_sym_1323, aux_sym_3308⟩ := aux_le_lem_1678 hn aux_sym_6281 c.factorial_pos h_step_25513 aux_sym_8407 aux_sym_6691 aux_sym_5404 aux_sym_9087 aux_sym_7089 aux_sym_4226 aux_sym_3940 h_step_40029
  have aux_sym_1403 : ∀ {x : aux_sym_5046 m ℝ} {r k}, k ≠ 0 → r • x ∈ Λ m → r ^ k • x ∈ Λ m := fun {x r k} aux_sym_5270 w => by
    simpa only [smul_smul, ← pow_succ, Nat.sub_one_add_one aux_sym_5270] using nsmul_mem w (r ^ (k - 1))
  have dq := fun k => aux_sym_10578 (aux_sym_6603 k q (aux_sym_3308 (.inl k)))
  have aux_sym_4711 : ∀ x ∈ Λ m, q ^ 2 • aux_sym_92 ψ x ∈ Λ m := fun x w => by
    simpa only [aux_sym_7060, smul_mul_assoc, mul_smul_comm, smul_smul, sq] using
      mul_mem (mul_mem (aux_sym_10578 (aux_sym_619 q (aux_sym_3308 (.inr 1)))) (lam w).2.2.1) (aux_sym_10578 (aux_sym_7014 q (aux_sym_3308 (.inr 0))))
  have dA : q ^ 2 • up ℝ (κ a₀) ∈ Λ m := aux_sym_1403 two_ne_zero (by
    obtain ⟨w, r⟩ : aux_sym_572 * aux_sym_1726 ∣ q := aux_sym_3308 (.inr 3)
    have := aux_sym_10578 (h_step_14060 _ (dvd_mul_right aux_sym_1726 w))
    rwa [← aux_sym_4640 (nsmul_mem aux_sym_2081 aux_sym_572), map_nsmul, map_nsmul, smul_smul, mul_comm, ← mul_assoc, ← r] at this)
  have lq : 2 * X + 2 * m + 1 ≤ q := Nat.le_of_dvd q0 (aux_sym_3308 (.inr 7))
  have aux_sym_1247 := Nat.le_self_pow two_ne_zero q
  obtain ⟨h_step_24564, core⟩ := core m ψ a κ P (q ^ 2) θ ⟨⟨sk, aux_eq_lem_13211 p, R.pair.2.1⟩, aux_sym_5336, km, aux_sym_1211, aux_sym_5653, fun x r w => aux_mem_lem_1234 R.aux_sym_947 r.symm
    (aux_sym_7960 _ (aux_sym_10948 r) fun v => hθ _ ▸ (w _ (aux_sym_9753 p₀ v)).symm), fun x r => aux_sym_4696 p.cm.2.2.2.1 (R.aux_sym_947 x (Commute.of_map aux_injective_lem_345 (aux_sym_6257 rfl r).symm)
      fun k => Commute.of_map aux_injective_lem_345 (aux_sym_6257 (Commute.map (p.lie k k).2.2.symm (up ℝ)) r).symm), ⟨aux_sym_918, aux_sym_7430⟩, pow_pos q0 2, by omega, aux_sym_4711,
    Set.forall_mem_insert.2 ⟨dA, Set.forall_mem_range.2 fun k => by rw [← aux_eq_lem_8227 (ρ := ρ₀), h_step_42327]; exact aux_sym_3459 dq (h_step_36088 q (aux_sym_3308 (.inr 4))) k⟩,
    Set.forall_mem_insert.2 ⟨by
      rwa [(Algebra.commute_of_mem_adjoin_singleton_of_commute (R := ℚ) (c := up ℝ (κ a₀)) (by
        simpa [← AlgHom.map_adjoin_singleton] using ⟨_, aux_sym_4640 aux_sym_2081 ▸ ((hκ _).2.2.2.2.2 rfl).1, rfl⟩) aux_sym_7430.symm).eq, mul_assoc, aux_sym_3199, mul_one],
      Set.forall_mem_range.2 fun k => by
        rw [hθ, h_step_38244, ← eq_of_matrix_lem_481, aux_sym_5940, eq_of_matrix_lem_481, eq_of_matrix_lem_481, mulVec_mulVec, ← aux_lem_31049]; exact aux_sym_3459 dq (h_step_43116 q (aux_sym_3308 (.inr 5))) k⟩⟩
    ((aux_sym_3308 (.inr 8)).pow two_ne_zero) hθ
  have aux_sym_2187 := Nat.le_self_pow c0.ne' (q ^ 2)
  refine ⟨((q ^ 2) ^ c) ^ 13, by positivity, ?_, ?_⟩
  · rw [pow_mul, pow_mul, pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.pow_le_pow_left aux_sym_1323 2) c) 13
  replace aux_sym_4711 := fun x w => aux_sym_1403 c0.ne' (aux_sym_4711 x w)
  replace dq := fun k => aux_sym_1403 c0.ne' (aux_sym_1403 two_ne_zero (dq k))
  have aux_sym_6275 := aux_sym_1403 c0.ne' (aux_sym_1403 two_ne_zero (aux_sym_10578 (aux_sym_2634 q (aux_sym_3308 (.inr 2)))))
  have aux_sym_6987 : (aux_sym_9261 D.L ℤ).det ∣ ((q ^ 2) ^ c : ℕ) := Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (((aux_sym_3308 (.inr 6)).pow two_ne_zero).pow c0.ne'))
  generalize (q ^ 2) ^ c = Q at *
  obtain ⟨e1, e2, aux_sym_5426⟩ := f.aux_sym_2758
  obtain ⟨F, hF⟩ : ∃ F, up ℝ F = θ e₁ := (lam h_step_24564).2.2.2.elim fun w r => ⟨(Q : ℚ)⁻¹ • w, by
    rw [map_smul, r, ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ (Nat.cast_ne_zero.2 (by omega))]⟩
  have h_step_50578 : ∀ b ∈ Subalgebra.centralizer ℚ (aux_sym_4881 ρ₀ a₀ (φ₀ * φ₁)), ∀ v, Commute (θ b) (aux_sym_3178 ρ (aux_sym_4062 (φ * φ') *ᵥ v)) := fun b r =>
    aux_sym_5444 _ (aux_sym_10948 (h_step_43632 b)) fun x => h_step_10021 (aux_sym_5273 r) (aux_sym_9753 p₀ _) (aux_sym_5202 r x)
  have nz : aux_sym_3178 ρ (aux_sym_4062 (φ * φ') *ᵥ aux_sym_8218 (ι'' *ᵥ 1)) * up ℝ F ≠ 0 := fun r => σ₁.hom.1.1 (funext fun k => by
    haveI : Nontrivial (aux_sym_5046 m ℚ) := ⟨⟨_, _, R.pair.2.1⟩⟩
    rw [← eq_of_matrix_lem_481, ← h_step_17050, eq_of_matrix_lem_481, ← h_step_38244, hF, ← h_step_23852 (aux_sym_9753 p₀ _) (aux_sym_5273 aux_sym_5426), ← hθ, (IsUnit.of_mul_eq_one _ aux_sym_918).mul_left_eq_zero,
      (IsUnit.of_mul_eq_one _ aux_sym_3199).mul_right_eq_zero, map_eq_zero_iff _ aux_injective_lem_345] at r
    exact (one_ne_zero (congrFun (fa _ (eq_zero_of_linear_map_lem_8 f.fx aux_sym_5336 km (mul_mem (aux_sym_9753 p₀ _) (aux_sym_5273 aux_sym_5426)) r)) k)).elim)
  have aux_sym_5853 := hF ▸ aux_sym_8240 p U' (hF ▸ h_step_50578 _ aux_sym_5426) nz
  have inj : Function.Injective (aux_sym_3178 ρ) := (injective_iff_map_eq_zero _).2 fun v r => aux_sym_8240 p (aux_sym_1800 R.cut.1) (f := 1)
    (fun _ => by simp) (x := (φ * φ') *ᵥ ι'' *ᵥ 1) (by simpa only [aux_eq_lem_4667, one_mulVec, map_one, mul_one, eq_of_matrix_lem_481] using left_ne_zero_of_mul nz)
    v (by simp [aux_eq_lem_4667, r])
  have aux_sym_3138 : h *ᵥ aux_sym_4062 (α * ι) *ᵥ (aux_sym_4062 φ₀ *ᵥ c₁ + c₀) = aux_sym_4062 φ *ᵥ aux_sym_816 (β * ι') c₁ + aux_sym_816 (α * ι) c₀ := by
    rw [mulVec_add, mulVec_add, aux_sym_5940]
    refine congrArg _ (inj ?_)
    rw [← (aux_eq_lem_16116 p aux_sym_2864).2.2, ← show _ = A' * aux_sym_3178 ρ (aux_sym_4062 _ *ᵥ _) from aux_sym_10311 _ (aux_lem_25222 p (aux_sym_8738 σ)), mul_assoc, (aux_eq_lem_16116 p aux_sym_2864).2.1, mul_one]; rfl
  have aux_sym_752 : ∀ {S v y}, (∀ b ∈ S, Commute (up ℝ b) (aux_sym_3178 ρ₀ v)) → (∀ x, (∀ b ∈ S, Commute b (aux_sym_6863 ρ₀ x)) → Commute y (θ (aux_sym_6863 ρ₀ x))) →
      Commute y (aux_sym_3178 ρ (h *ᵥ aux_sym_4062 (α * ι) *ᵥ v)) := fun r k => mem_of_submodule_lem_127 r (W := (aux_sym_5368 _).toSubmodule.comap
    (aux_sym_3178 ρ ∘ₗ h.mulVecLin ∘ₗ (aux_sym_4062 (α * ι)).mulVecLin)) fun x w => (h_step_38244 x ▸ k x w :)
  have hA : (fun x => aux_sym_816 φ x + aux_sym_816 (α * ι) c₀) '' W.aux_sym_4831 H (aux_sym_1372 l') = (aux_sym_4062 (φ * φ') *ᵥ · + (aux_sym_4062 φ *ᵥ aux_sym_816 (β * ι') c₁ + aux_sym_816 (α * ι) c₀)) '' H'.X := by
    rw [← σ'.aux_sym_4418, Set.image_image]
    exact Set.image_congr fun x _ => by rw [aux_eq_lem_15563, ← mulVec_mulVec, ← add_assoc, ← mulVec_add]; rfl
  have fx := hA.superset.trans ((Set.image_mono (Set.sep_subset _ _)).trans σ.aux_sym_4418.subset)
  rw [hA]
  generalize aux_sym_4062 φ *ᵥ aux_sym_816 (β * ι') c₁ + aux_sym_816 (α * ι) c₀ = c' at *
  have aux_sym_1681 : ∀ b ∈ Subalgebra.centralizer ℚ (aux_sym_4881 ρ₀ a₀ (φ₀ * φ₁)), e₁ * b * e₁ = b → ∀ w, Commute (aux_sym_3313 ρ z (aux_sym_4062 (φ * φ') *ᵥ w + c')) (θ b) :=
    fun b r k w => (aux_lem_18619 p (h_step_43632 b).symm (by
      have := aux_sym_752 (S := {b}) (by rintro _ rfl; exact iso _ r k) fun x w => h_step_10021 (aux_sym_5273 r) (aux_sym_9753 p₀ _) (w b rfl)
      rw [← hy₁, show aux_sym_4062 φ₀ *ᵥ _ + c₀ = aux_sym_4062 (φ₀ * φ₁) *ᵥ y₁ + (aux_sym_4062 φ₀ *ᵥ c₁ + c₀) by
        rw [aux_eq_lem_15563, ← mulVec_mulVec, ← add_assoc, ← mulVec_add]; rfl, mulVec_add, mulVec_add, h_step_17050, aux_sym_3138] at this
      simpa only [← map_add, mulVec_sub, ← add_assoc, sub_add_cancel] using! (h_step_50578 b r (w - aux_sym_4062 ι'' *ᵥ y₁)).add_right this)).symm
  rintro N g₀ _ aux_sym_3759 rfl _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ cg g1 g2 aux_sym_8244
  choose w hw using cg
  have eg : up ℝ (aux_sym_7836.aux_sym_3395 g₀) = 1 + (Q ^ 13 * N) • (Int.castRingHom ℝ).mapMatrix (of w) := by
    rw [← map_nsmul, ← map_one (Int.castRingHom ℝ).mapMatrix, ← map_add, ← sub_eq_iff_eq_add'.1 (Matrix.ext fun i j =>
      (hw i j).trans (nsmul_eq_mul _ _).symm : g₀ - 1 = (Q ^ 13 * N) • of w)]
    exact Matrix.ext fun _ _ => Rat.cast_intCast _
  have h_step_44135 : (Int.castRingHom ℝ).mapMatrix (of w) ∈ Λ m := ⟨_, rfl⟩
  replace g1 := sk.aux_sym_3790.1 (show (up ℝ (aux_sym_7836.aux_sym_3395 g₀))ᵀ * _ * _ = _ by simpa only [map_mul, aux_eq_lem_12487] using congrArg (up ℝ) g1)
  replace g2 := congrArg (up ℝ) g2
  rw [map_mul, map_sub, map_one] at g2
  change up ℝ _ * (_ * up ℝ _) = _ * up ℝ _ * up ℝ _ at aux_sym_8244
  change ∃ γ ∈ _, _ ∧ _ ∧ _ ∧ ∀ y, aux_sym_4062 l *ᵥ y = y → up ℝ _ * (_ * up ℝ _) = _ * up ℝ _ * up ℝ _
  generalize up ℝ (aux_sym_7836.aux_sym_3395 g₀) = g, (Int.castRingHom ℝ).mapMatrix (of w) = w, up ℝ e' = E at *
  subst h_step_23773
  have aux_sym_6886 := aux_sym_6886 p (aux_lem_12690 p R.cut.2.1 R.pair.2.2 (fx ⟨x, hx, rfl⟩).1)
  have d0 := f.fx.sk.iff.2 (p₀.inv i).2.2.2.2.1
  have aux_sym_10280 := (h_step_23852 (aux_sym_5273 aux_sym_2158) (aux_sym_5273 aux_sym_2158)).symm.trans (congrArg θ (p₀.inv i).2.2.2.1)
  have E2 := h_step_36460 (aux_sym_5273 aux_sym_2158) d0
  have aux_sym_5369 := (h_step_23852 (aux_sym_5273 aux_sym_5426) (aux_sym_5273 aux_sym_5426)).symm.trans (congrArg θ e1)
  have aux_sym_4354 := h_step_36460 (aux_sym_5273 aux_sym_5426) e2
  have aux_sym_8988 := (h_step_23852 (aux_sym_5273 aux_sym_5426) (aux_sym_5273 aux_sym_2158)).symm.trans (congrArg θ aux_sym_2758)
  have aux_sym_4970 : θ (e₀ i) * θ e₁ = θ e₁ := by simpa only [sk.mul, E2, aux_sym_4354] using congrArg (aux_sym_92 ψ) aux_sym_8988
  have h_step_27324 : ∀ {y}, y ∈ H'.X → Commute (aux_sym_3313 ρ z (aux_sym_4062 (φ * φ') *ᵥ y + c')) (θ (e₀ i)) := fun r =>
    (aux_lem_18619 p (h_step_43632 _).symm ((cr _).1 (fx ⟨_, r, rfl⟩).2)).symm
  have aux_sym_2264 : ∀ y, Commute (aux_sym_3313 ρ z y) (up ℝ a) := fun y => (aux_lem_18619 p (Commute.refl _) (aux_lem_7826 p y).symm).symm
  have aux_sym_9936 := aux_sym_1681 _ aux_sym_5426 (by rw [e1, e1])
  have aux_sym_10862 := aux_sym_9628 sk g1 g2 E2 (h_step_27324 hx) aux_sym_8244 aux_sym_8988 aux_sym_4970 (aux_sym_9936 x') aux_sym_6886 (aux_sym_9936 x) aux_sym_3759 aux_sym_4711 eg h_step_44135 h_step_24564 (by
    have l := aux_le_lem_2439 sk aux_sym_6886 aux_sym_5369 aux_sym_4354 (.one_right _) (aux_sym_9936 x) (.one_left _)
    simp only [one_mul, sk.aux_sym_62, trace_one, Fintype.card_fin] at l
    exact (mul_le_mul_of_nonneg_left l two_pos.le).trans_lt (by exact_mod_cast (by omega : 2 * m < Q)))
  have ga := aux_sym_9628 sk g1 g2 E2 (h_step_27324 hx) aux_sym_8244 (k := up ℝ a * θ (e₀ i)) (by rw [mul_assoc, aux_sym_10280]) (by rw [← mul_assoc, ← (h_step_43632 _).eq, mul_assoc, aux_sym_10280])
    ((aux_sym_2264 _).mul_right (h_step_27324 hx')) aux_sym_6886 ((aux_sym_2264 _).mul_right (h_step_27324 hx)) aux_sym_3759 aux_sym_4711 eg h_step_44135 (by
      obtain ⟨r, k, w⟩ := aux_sym_9322 R.den.2.2.2.1
      simpa only [one_smul, mul_smul_comm] using mul_mem (aux_sym_10578 (w 1 (le_antisymm k.2 k.1).dvd)) aux_sym_6275) (by
      have l := aux_le_lem_2439 sk aux_sym_6886 aux_sym_10280 E2 (aux_sym_2264 _) (h_step_27324 hx) (h_step_43632 _)
      rw [da', neg_mul, ← map_mul, trace_neg, trace_alg_hom_eq_lem, ← map_neg] at l
      exact (mul_le_mul_of_nonneg_left (l.trans (Rat.cast_le.2 R.den.2.2.2.2.1)) two_pos.le).trans_lt
        (by exact_mod_cast (by omega : 2 * X < Q)))
  have aux_sym_7481 : Commute (up ℝ a) w := aux_eq_lem_12967 (mul_pos (pow_pos (by omega : 0 < Q) 13) aux_sym_3759) (by
    have : up ℝ a * g = g * up ℝ a := by
      linear_combination (norm := noncomm_ring) ga.eq + up ℝ a * g2 + up ℝ a * aux_sym_3303 sk g1 g2 E2 - g2 * up ℝ a + (g - 1) * (h_step_43632 (e₀ i)).eq
    simpa only [eg, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, add_right_inj] using this)
  have h_step_24144 : aux_sym_92 ψ g * θ e₁ = θ e₁ * aux_sym_92 ψ g := by simpa only [sk.mul, aux_sym_4354] using congrArg (aux_sym_92 ψ) aux_sym_10862.eq
  have aux_sym_10206 : aux_sym_92 ψ (1 - θ e₁ + g * θ e₁) = 1 - θ e₁ + θ e₁ * aux_sym_92 ψ g := by rw [map_add, map_sub, sk.aux_sym_62, sk.mul, aux_sym_4354]
  obtain ⟨G, v, aux_sym_6589, h_step_37178, aux_sym_10825, aG, G2, aux_sym_8878, aux_sym_2249⟩ := core (Q ^ 4 * N) _ (1 - θ e₁ + g * θ e₁) (w * Q • θ e₁) aux_sym_6886 (aux_sym_2264 _).symm
    (mul_pos (pow_pos (by omega) 4) aux_sym_3759) (by
      simp only [eg, add_mul, one_mul, smul_mul_assoc, mul_smul_comm]; module) (mul_mem h_step_44135 h_step_24564) (aux_sym_7481.mul_right ((h_step_43632 _).smul_right Q)) (by
      rw [aux_sym_10206]
      linear_combination (norm := noncomm_ring) aux_sym_5369 + aux_sym_5369 - aux_sym_10862.eq * θ e₁ - g * aux_sym_5369 - θ e₁ * h_step_24144 - aux_sym_5369 * aux_sym_92 ψ g + θ e₁ * g1 * θ e₁)
    (by linear_combination (norm := noncomm_ring) aux_sym_5369 - g * aux_sym_5369) fun b r k => ⟨aux_sym_1681 b r k x, by
      have u1 : θ e₁ * θ b = θ b := (h_step_23852 (aux_sym_5273 aux_sym_5426) (aux_sym_5273 r)).symm.trans (congrArg θ (by rw [← k, ← mul_assoc, ← mul_assoc, e1]))
      have aux_sym_8753 : θ b * θ e₁ = θ b := (h_step_23852 (aux_sym_5273 r) (aux_sym_5273 aux_sym_5426)).symm.trans (congrArg θ (by rw [← k, mul_assoc, e1]))
      rw [aux_sym_10206, ← h_step_24144, ← aux_sym_10862.eq, add_mul, sub_mul, one_mul, mul_assoc _ _ (θ b), u1, sub_self, zero_add, mul_assoc, mul_add, mul_sub,
        ← mul_assoc _ _ g, aux_sym_8753, mul_one, sub_self, zero_add, ← mul_assoc]
      exact aux_sym_7980 sk g1 g2 E2 (h_step_27324 hx) aux_sym_8244 (by rw [← aux_sym_8753, mul_assoc, aux_sym_8988]) (by rw [← u1, ← mul_assoc, aux_sym_4970]) (aux_sym_1681 b r k x')⟩
  have aux_sym_6612 := aux_sym_4391 p (aux_sym_1800 R.cut.1)
  simp only [aux_eq_lem_4667, mulVecLin_one, LinearMap.comp_id] at aux_sym_6612
  obtain rfl : l = α * t i * α⁻¹ := by rw [← hl, mul_assoc, aux_decl_695 h_step_24263, mul_one]
  refine (aux_decl_348 p U' inj aux_sym_3759 (by omega) dq aux_sym_6987 aux_sym_4711 (aux_eq_lem_6556 (aux_lem_28435 (aux_lem_28435 h_step_24263 (p.inv i).1) (aux_lem_29732 h_step_24263)).2.2) (by
    rw [← aux_eq_lem_15563, ← mul_assoc, ← mul_assoc, hl, mul_assoc α, (p.inv i).2.1, mul_one, aux_decl_695 h_step_24263, aux_eq_lem_4667]) cr (h_step_43632 _).symm aux_sym_10280 E2 aux_sym_6275 aux_sym_4970 aux_sym_5853
    ⟨hx, fx ⟨_, hx, rfl⟩⟩ ⟨hx', fx ⟨_, hx', rfl⟩⟩ aux_sym_6886 (aux_sym_9936 x) eg h_step_44135 g1 g2 aux_sym_8244 aux_sym_10862 h_step_37178 aux_sym_6589 aux_sym_10825 aG (by
      linear_combination (norm := noncomm_ring) G2 + (g - 1) * aux_sym_5369) (aux_sym_8878 _ aux_sym_5426) (aux_sym_8878 _ aux_sym_2158) (aux_sym_3138 ▸ aux_sym_752 (S := aux_sym_4881 ρ₀ a₀ (φ₀ * φ₁))
      (Set.forall_mem_insert.2 ⟨(aux_lem_7826 p₀ _).symm, Set.forall_mem_range.2 fun k => by rw [aux_lem_31049, ← eq_of_matrix_lem_481]; exact (aux_lem_25222 p₀ U₀ _).symm⟩)
      fun x r => (aux_sym_8878 _ r).symm) (aux_sym_7960 _ (aux_sym_2903 aG aux_sym_6612) fun x => aux_sym_2249 0 _ aux_sym_6612 ?_ _ ⟨x, rfl⟩)
    (aux_sym_5444 _ (aux_sym_2903 aG (aux_sym_4391 p U')) fun x => aux_sym_2249 1 _ (aux_sym_4391 p U') ?_ _ ⟨x, rfl⟩)).imp fun γ r => ⟨r.1, aux_injective_lem_345 (K := ℝ) ?_, r.2.2⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨_, (h_step_38244 x).symm⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨aux_sym_4062 ι'' *ᵥ aux_sym_8218 x, ((h_step_38244 _).trans (congrArg _ ((congrArg (h *ᵥ _ *ᵥ ·) (eq_of_matrix_lem_481 _ x).symm).trans (h_step_17050 _)))).symm⟩
  rw [map_mul, map_mul _ _ (aux_sym_3395 γ), show up ℝ (aux_sym_3395 γ) = aux_sym_7426 ℝ γ from Matrix.ext fun _ _ => Rat.cast_intCast _]
  exact r.2.1

end aux_sym_6671.aux_sym_532

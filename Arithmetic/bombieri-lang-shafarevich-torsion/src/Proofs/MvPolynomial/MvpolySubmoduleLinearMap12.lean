import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLe5
import Proofs.MvPolynomial.MvpolyIdealAlgHom3
import Proofs.MvPolynomial.MvpolyMatrixDet19
set_option autoImplicit false

namespace AuxNs6005.M.AuxNs6554
end AuxNs6005.M.AuxNs6554
namespace AuxNs3345.M.AuxNs6554
open AuxNs6005 AuxNs6005.M.AuxNs6554
variable [AuxNs51]
attribute [local irreducible] AuxNs3482.aux_sym_8248
open MvPolynomial aux_sym_10583 AuxNs AuxNs5267 AuxNs3482 aux_sym_5167.V.aux_sym_7037 AuxNs3482.C.AuxNs1804
open AuxNs3482.C (aux_sym_7649)
open Fintype (card)
noncomputable section
def aux_sym_10453 (k j : ℕ) (U : ℝ) (a : auxDef_177) : Prop := aux_sym_10004.aux_sym_2211 ![1, a] ≤ ((T 37 k : ℕ) : ℝ) ^ j * U
def aux_decl_311 (N d : ℕ) : (aux_sym_2678 N d → aux_sym_7787) →ₗ[aux_sym_7787] AuxStruct153 N aux_sym_7787 :=
  ⟨⟨aux_sym_7649, fun a b => by simp [aux_sym_7649, add_smul, Finset.sum_add_distrib]⟩, fun c a => by simp [aux_sym_7649, mul_smul, Finset.smul_sum]⟩
variable {k j N d M κ δ G : ℕ} {U : ℝ} {a b : auxDef_177} {ι : Type} [Fintype ι]
theorem aux_sym_10448 {i n : ℕ} (h : n ≤ 65536) : n ≤ T i k := h.trans (aux_lem_30024 i k)
theorem AuxNs249 : (1 : ℝ) ≤ (T 37 k : ℕ) := Nat.one_le_cast.2 (aux_sym_10448 (by norm_num))
theorem aux_decl_53 (h : N ≤ T 20 k) (h' : d ≤ T 20 k) : card (aux_sym_2678 N d) ≤ T 23 k :=
  (show _ = (d + 1) ^ (N + 1) by simp).trans_le (aux_decl_769 3 20 (Le.pow (Le.add (.aux_decl_256 h') .aux_sym_373) (Le.add (.aux_decl_256 h) .aux_sym_373)))
theorem aux_sym_251 (h : M ≤ k) {i : ℕ} (h' : card ι ≤ T (i + 1) k) : card (Fin (M + 1) × ι) ≤ T (i + 2) k :=
  (show _ = (M + 1) * card ι by simp).trans_le (aux_decl_769 1 (i + 1) (Le.mul (.aux_decl_256 (aux_decl_769 1 0 (Le.add (.aux_decl_256 (aux_sym_8093 0)) .aux_sym_373))) (.aux_decl_256 h')))
theorem aux_lem_13016 (fr : auxDef_12162) (w : Fin (N + 1) → auxDef_177) (u : aux_sym_2678 N d → auxDef_177) :
    eval (fun i => (w i : aux_sym_7787)) (aux_sym_7649 fun μ => (u μ : aux_sym_7787)) = (eval w (aux_sym_7649 u) : auxDef_177) :=
  (congrArg (eval _) (((fr auxDef_177 N d).1 u).2 aux_sym_7787 (algebraMap auxDef_177 aux_sym_7787)).symm).trans (map_eval (algebraMap auxDef_177 aux_sym_7787) w _).symm
variable (u1 : 1 ≤ U)
include u1
theorem aux_sym_62 : 1 ≤ ((T 37 k : ℕ) : ℝ) ^ j * U := one_le_mul_of_one_le_of_one_le (one_le_pow₀ AuxNs249) u1
theorem up {j' : ℕ} (h : aux_sym_10453 k j U a) (l : j ≤ j') : aux_sym_10453 k j' U a :=
  h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ AuxNs249 l) (zero_le_one.trans u1))
theorem aux_sym_212 {c : ℕ} (l : c ≤ T 37 k) (h : aux_sym_10004.aux_sym_2211 ![1, a] ≤ c * (((T 37 k : ℕ) : ℝ) ^ j * U)) : aux_sym_10453 k (j + 1) U a := h.trans (by
  rw [pow_succ', mul_assoc]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) (zero_le_one.trans (aux_sym_62 u1)))
theorem lo (h : aux_sym_10004.aux_sym_2211 ![1, a] ≤ U) : aux_sym_10453 k j U a := h.trans (le_mul_of_one_le_left (zero_le_one.trans u1) (one_le_pow₀ AuxNs249))
variable (ev : aux_sym_6202)
include ev
theorem aux_sym_3346 (p : Prop) [Decidable p] : aux_sym_10453 k j U (if p then 1 else 0) := lo u1 (by
  have a := ev.2.2 1
  have b := ev.2.2 0
  rw [Nat.cast_one, Nat.cast_one] at a
  rw [Nat.cast_zero, Nat.cast_zero] at b
  split_ifs
  exacts [a.trans u1, b.trans (zero_le_one.trans u1)])
theorem aux_sym_5830 {g : ℕ} {R : MvPolynomial ι ℤ} {c : ι → auxDef_177} (l : card ι ≤ T 26 k) (b : aux_sym_388 g R) (l' : g ≤ T 26 k)
    (h : ∀ i, aux_sym_10453 k j U (c i)) : aux_sym_10453 k (j + 1) U (aeval c R) := aux_sym_212 u1 (aux_decl_548 (aux_le_lem_10082 le_rfl)) (ev.1 ι _ R c _ l (aux_lem_6453 l' b) (aux_sym_62 u1) h)
theorem aux_sym_1101 {c d : auxDef_177} (p : aux_sym_10453 k j U a) (q : aux_sym_10453 k j U b) (r : aux_sym_10453 k j U c) (s : aux_sym_10453 k j U d) : aux_sym_10453 k (j + 1) U (a * b - c * d) := by
  simpa using aux_sym_5830 u1 ev (c := ![a, b, c, d]) (aux_sym_10448 (by simp)) (aux_lem_22836 (aux_lem_18098 (mvpoly_lem_228 0) (mvpoly_lem_228 1)) (aux_lem_18098 (mvpoly_lem_228 2) (mvpoly_lem_228 3))) (aux_sym_10448 (by norm_num))
    fun i => by fin_cases i; exacts [p, q, r, s]
theorem aux_decl_262 {a b : ι → auxDef_177} (l : card ι ≤ T 24 k) (p : ∀ i, aux_sym_10453 k j U (a i)) (q : ∀ i, aux_sym_10453 k j U (b i)) : aux_sym_10453 k (j + 1) U (∑ i, a i * b i) := by
  simpa using aux_sym_5830 u1 ev (c := Sum.elim a b) (Fintype.card_sum.trans_le (aux_decl_769 1 24 (Le.add (.aux_decl_256 l) (.aux_decl_256 l))))
    (card_sum_of_mvpoly_lem_3 (g := 1 + 1) (f := fun i => X (Sum.inl i) * X (Sum.inr i)) fun i => aux_lem_18098 (mvpoly_lem_228 _) (mvpoly_lem_228 _)).1
    (aux_decl_769 1 24 (Le.add .aux_sym_373 (.aux_decl_256 l))) (Sum.rec p q)
theorem aux_sym_176 {w : ι → auxDef_177} {μ : ι → ℕ} (l : card ι ≤ T 24 k) (l' : d ≤ T 24 k) (m : ∀ i, μ i ≤ d) (p : ∀ i, aux_sym_10453 k j U (w i)) :
    aux_sym_10453 k (j + 1) U (∏ i, w i ^ μ i) := by
  simpa using aux_sym_5830 u1 ev (aux_decl_548 l) (card_sum_of_mvpoly_lem_3 fun i => aux_lem_6453 ((mul_one _).trans_le (m i)) (aux_lem_20122 (mvpoly_lem_228 i) (μ i))).2
    (aux_decl_769 1 24 (Le.mul (.aux_decl_256 l) (.aux_decl_256 l'))) p
theorem aux_sym_5003 {w : Fin (N + 1) → auxDef_177} {u : aux_sym_2678 N d → auxDef_177} (h : N ≤ T 20 k) (h' : d ≤ T 20 k) (p : ∀ i, aux_sym_10453 k j U (u i)) (q : ∀ i, aux_sym_10453 k j U (w i)) :
    aux_sym_10453 k (j + 2) U (eval w (aux_sym_7649 u)) := by
  simp only [aux_sym_7649, map_sum, smul_eval]
  refine aux_decl_262 u1 ev (aux_decl_548 (aux_decl_53 h h')) (fun i => up u1 (p i) j.le_succ) fun μ => ?_
  unfold aux_sym_10004.aux_sym_6281
  split_ifs
  · simpa using aux_sym_176 u1 ev ((Fintype.card_fin _).trans_le (aux_decl_769 1 20 (Le.add (.aux_decl_256 h) .aux_sym_373))) (aux_decl_548 h') (fun i => Nat.le_of_lt_succ (μ i).2) q
  · simpa using aux_sym_3346 u1 ev False
variable (li : aux_sym_556) {D : aux_sym_9860 M κ δ} {Y : Set (auxDef_7064 M)} (aux_sym_9054 : D.aux_sym_10647 G Y) (aux_sym_2681 : ∀ x ∈ Y, D.I ≤ aux_sym_407 aux_sym_7787 x)
include li aux_sym_9054 aux_sym_2681
section
variable {γ : Type} (l : card ι ≤ T 26 k) (Φ : γ → (ι → aux_sym_7787) →ₗ[aux_sym_7787] AuxStruct153 M aux_sym_7787) (h_step_37178 : d ≤ G) (hh : ∀ r u, (Φ r u).IsHomogeneous d)
  (aux_sym_6589 : ∀ x ∈ Y, ∃ c ≠ 0, ∀ r (u : ι → auxDef_177), (∀ i, aux_sym_10453 k 0 U (u i)) → ∃ v : auxDef_177, aux_sym_10453 k j U v ∧ c * eval x (Φ r fun i => u i) = v)
  {u : ι → aux_sym_7787} (h : ∀ r, Φ r u ∈ D.I)
include l h_step_37178 hh aux_sym_6589 h
theorem aux_sym_376 {V : Type} [AddCommGroup V] [Module aux_sym_7787 V] (φ : (ι → aux_sym_7787) →ₗ[aux_sym_7787] V) (z : φ u ≠ 0) : ∃ u' : ι → auxDef_177,
    (∀ i, aux_sym_10453 k (j + 1) U (u' i)) ∧ (∀ r, Φ r (fun i => u' i) ∈ D.I) ∧ φ (fun i => u' i) ≠ 0 ∧ ∀ i, u i = 0 → u' i = 0 := by
  classical
  choose c c0 aux_sym_6589 using aux_sym_6589
  choose v v1 v2 using fun (a : Y × γ) i => aux_sym_6589 a.1 a.1.2 a.2 (fun i' => if i = i' then 1 else 0) fun _ => aux_sym_3346 u1 ev _
  have e : ∀ (a : Y × γ) u, c a.1 a.1.2 * eval a.1 (Φ a.2 u) = ∑ i, u i * v a i := fun a u => by
    rw [LinearMap.pi_apply_eq_sum_univ, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eval, mul_left_comm, ← v2]
    simp only [apply_ite (Subtype.val : auxDef_177 → aux_sym_7787), OneMemClass.coe_one, ZeroMemClass.coe_zero]
  obtain ⟨u', p1, p2, aux_sym_838, aux_sym_2364⟩ := li _ ι V v φ u _ (aux_sym_62 u1) v1 (fun a => by rw [← e, aux_sym_340.aux_sym_7508.ev (aux_sym_2681 _ a.1.2) (h _), mul_zero]) z
  refine ⟨u', fun i => aux_sym_212 u1 (aux_le_lem_10082 l) (p1 i), fun r => by_contra fun n => ?_, aux_sym_838, aux_sym_2364⟩
  obtain ⟨x, m, q⟩ := aux_sym_9054 _ ⟨n, _, h_step_37178, hh _ _⟩
  exact mul_ne_zero (c0 x m) q ((e (⟨x, m⟩, r) _).trans ((map_sum (algebraMap auxDef_177 aux_sym_7787) (fun i => u' i * v (⟨x, m⟩, r) i) _).symm.trans
    (congrArg (algebraMap auxDef_177 aux_sym_7787) (p2 (⟨x, m⟩, r)))))
theorem aux_eq_zero_lem_1297 {μ : ι} (z : u μ ≠ 0) : ∃ u' : ι → auxDef_177,
    (∀ i, aux_sym_10453 k (j + 2) U (u' i)) ∧ (∀ r, Φ r (fun i => u' i) ∈ D.I) ∧ u' μ = 1 ∧ ∀ i, u i = 0 → u' i = 0 := by
  obtain ⟨u', p1, p2, aux_sym_838, aux_sym_2364⟩ := aux_sym_376 u1 ev li aux_sym_9054 aux_sym_2681 l Φ h_step_37178 hh aux_sym_6589 h (LinearMap.proj μ) z
  refine ⟨fun i => u' i / u' μ, fun i => aux_sym_212 u1 (c := 2) (aux_sym_10448 (by norm_num)) ((ev.2.1 _ _).trans ((add_le_add (p1 i) (p1 μ)).trans_eq
    (two_mul _).symm)), fun r => ?_, div_self fun z => aux_sym_838 (congrArg Subtype.val z), fun i o => by simp [aux_sym_2364 i o]⟩
  rw [show (fun i => ((u' i / u' μ : auxDef_177) : aux_sym_7787)) = (u' μ : aux_sym_7787)⁻¹ • fun i => (u' i : aux_sym_7787) from _root_.funext fun i =>
    (map_div₀ (algebraMap auxDef_177 aux_sym_7787) _ _).trans (div_eq_inv_mul _ _), map_smul]
  exact Submodule.smul_of_tower_mem _ _ (p2 r)
end
theorem aux_sym_8427 (fr : auxDef_12162) (l : M ≤ k) (l1 : N ≤ T 20 k) (aux_sym_1247 : d ≤ T 20 k) (π : AuxStruct153 N aux_sym_7787 →ₐ[aux_sym_7787] AuxStruct153 M aux_sym_7787)
    (hπ : ∀ P, P.IsHomogeneous d → (π P).IsHomogeneous d) {Z : Fin (M + 1) → AuxStruct153 M aux_sym_7787} {z : ℕ} (aux_sym_5944 : ∀ i, (Z i).IsHomogeneous z)
    (h_step_37178 : d + z ≤ G) (aux_sym_6589 : ∀ x ∈ Y, ∃ (w : Fin (N + 1) → auxDef_177) (q : Fin (M + 1) → auxDef_177) (c : aux_sym_7787), c ≠ 0 ∧ (∀ i, aux_sym_10453 k 2 U (w i)) ∧
      aux_sym_9554 U q ∧ (∀ P, eval x (π P) = eval (fun i => (w i : aux_sym_7787)) P) ∧ ∀ i, c * eval x (Z i) = q i) {γ : Type} (r s : γ → Fin (M + 1))
    {a : Fin (M + 1) → aux_sym_2678 N d → aux_sym_7787} (h : ∀ g, π (aux_sym_7649 (a (r g))) * Z (s g) - π (aux_sym_7649 (a (s g))) * Z (r g) ∈ D.I) {i}
    (o : π (aux_sym_7649 (a i)) ∉ D.I) : ∃ a' : Fin (M + 1) × aux_sym_2678 N d → auxDef_177, (∀ i, aux_sym_10453 k 6 U (a' i)) ∧ (∀ g, π (aux_sym_7649 fun μ => a' (r g, μ)) * Z (s g) -
      π (aux_sym_7649 fun μ => a' (s g, μ)) * Z (r g) ∈ D.I) ∧ π (aux_sym_7649 fun μ => a' (i, μ)) ∉ D.I := by
  let L i : (Fin (M + 1) × aux_sym_2678 N d → aux_sym_7787) →ₗ[aux_sym_7787] AuxStruct153 M aux_sym_7787 := π.toLinearMap ∘ₗ aux_decl_311 N d ∘ₗ LinearMap.funLeft aux_sym_7787 aux_sym_7787 (Prod.mk i)
  have hL : ∀ i u, (L i u).IsHomogeneous d := fun i u => hπ _ ((fr aux_sym_7787 N d).1 _).1
  refine (aux_sym_376 u1 ev li aux_sym_9054 aux_sym_2681 (j := 5) (aux_decl_548 (aux_sym_251 l (aux_decl_53 l1 aux_sym_1247))) (fun g => LinearMap.mulRight aux_sym_7787 (Z (s g)) ∘ₗ L (r g) -
    LinearMap.mulRight aux_sym_7787 (Z (r g)) ∘ₗ L (s g)) h_step_37178 (fun g u => ((hL _ u).mul (aux_sym_5944 _)).sub ((hL _ u).mul (aux_sym_5944 _))) (fun x m => ?_)
    (u := fun p => a p.1 p.2) h ((Ideal.Quotient.mkₐ aux_sym_7787 D.I).toLinearMap ∘ₗ L i) (mt Ideal.Quotient.eq_zero_iff_mem.1 o)).imp
      fun _ p => ⟨p.1, p.2.1, mt Ideal.Quotient.eq_zero_iff_mem.2 p.2.2.1⟩
  obtain ⟨w, q, c, c0, h1, h2, h3, h4⟩ := aux_sym_6589 x m
  have t := fun (u : Fin (M + 1) × aux_sym_2678 N d → auxDef_177) (p : ∀ i, aux_sym_10453 k 0 U (u i)) i => aux_sym_5003 u1 ev l1 aux_sym_1247 (fun μ => up u1 (p (i, μ)) zero_le_two) h1
  refine ⟨c, c0, fun g u p => ⟨_, aux_sym_1101 u1 ev (t u p (r g)) (lo u1 (h2 (s g))) (t u p (s g)) (lo u1 (h2 (r g))), ?_⟩⟩
  show c * eval x (π (aux_sym_7649 fun μ => (u (r g, μ) : aux_sym_7787)) * _ - π (aux_sym_7649 fun μ => (u (s g, μ) : aux_sym_7787)) * _) = _
  rw [map_sub, map_mul, map_mul, h3, h3, aux_lem_13016 fr, aux_lem_13016 fr, AddSubgroupClass.coe_sub, MulMemClass.coe_mul, MulMemClass.coe_mul, ← h4, ← h4]
  ring
theorem sum_mem_lem_31 (fr : auxDef_12162) (l : M ≤ k) (l1 : δ ≤ T 20 k) (aux_sym_1247 : d ≤ T 20 k) (h_step_37178 : d + δ ≤ G)
    (aux_sym_6589 : ∀ x ∈ Y, ∃ p : Fin (M + 1) → auxDef_177, aux_sym_9554 U p ∧ x = fun i => (p i : aux_sym_7787)) {f : Fin (M + 1) × aux_sym_2678 M δ → auxDef_177} (c1 : ∀ i, aux_sym_10453 k 6 U (f i))
    {c : aux_sym_7787} (c0 : c ≠ 0) (hc : ∀ i, (aux_sym_7649 fun μ => (f (i, μ) : aux_sym_7787)) - C c * D.F i ∈ D.I) {i} {g : Fin (M + 1) → AuxStruct153 M aux_sym_7787}
    (h : X i ^ (d + δ) - ∑ l, g l * D.F l ∈ D.I ∧ ∀ l, (g l).IsHomogeneous d) : ∃ g' : Fin (M + 1) × aux_sym_2678 M d → auxDef_177, (∀ q, aux_sym_10453 k 12 U (g' q)) ∧
      X i ^ (d + δ) - ∑ l, (aux_sym_7649 fun μ => (g' (l, μ) : aux_sym_7787)) * aux_sym_7649 (fun μ => (f (l, μ) : aux_sym_7787)) ∈ D.I := by
  have hf := fun N d u => ((fr aux_sym_7787 N d).1 u).1
  choose γ hγ using fun l => (fr aux_sym_7787 M d).2.1 _ (h.2 l)
  obtain ⟨Φ, e⟩ : ∃ Φ : (Option (Fin (M + 1) × aux_sym_2678 M d) → aux_sym_7787) →ₗ[aux_sym_7787] AuxStruct153 M aux_sym_7787, ∀ u, Φ u = u none • X i ^ (d + δ) -
      ∑ l, (aux_sym_7649 fun μ => u (some (l, μ))) * aux_sym_7649 (fun μ => (f (l, μ) : aux_sym_7787)) := ⟨(LinearMap.proj none).smulRight _ - ∑ l,
    LinearMap.mulRight aux_sym_7787 _ ∘ₗ aux_decl_311 M d ∘ₗ LinearMap.funLeft aux_sym_7787 aux_sym_7787 fun μ => some (l, μ), fun u => by
      rw [LinearMap.sub_apply, LinearMap.sum_apply]; rfl⟩
  refine (aux_eq_zero_lem_1297 u1 ev li aux_sym_9054 aux_sym_2681 (j := 10) (Fintype.card_option.trans_le (aux_decl_769 1 24 (Le.add (.aux_decl_256 (aux_sym_251 l (aux_decl_53 (aux_sym_8093 20) aux_sym_1247)))
    .aux_sym_373))) (fun _ : Unit => Φ) h_step_37178 (fun _ u => e u ▸ IsHomogeneous.sub ((homogeneousSubmodule _ _ _).smul_mem _ (isHomogeneous_X_pow _ _))
      (.sum _ _ _ fun l _ => (hf _ _ _).mul (hf _ _ _))) (fun x m => ?_) (u := fun o => o.elim c fun q => γ q.1 q.2) (fun _ => ?_) (μ := none) c0).elim
      fun u ⟨p, q, r, _⟩ => ⟨fun q => u (some q), fun _ => p _, by simpa only [e, r, OneMemClass.coe_one, one_smul] using q ()⟩
  · obtain ⟨p, h, rfl⟩ := aux_sym_6589 x m
    refine ⟨1, one_ne_zero, fun _ u q => ⟨_, aux_sym_1101 u1 ev (up u1 (q none) (Nat.zero_le _)) (aux_sym_176 u1 ev (w := fun _ : Unit => p i) (aux_sym_10448 (by simp))
      (aux_decl_769 1 20 (Le.add (.aux_decl_256 aux_sym_1247) (.aux_decl_256 l1))) (fun _ => le_rfl) fun _ => lo u1 (h i)) (aux_decl_262 u1 ev ((Fintype.card_fin _).trans_le
        (aux_decl_769 1 0 (Le.add (.aux_decl_256 (aux_sym_8093 0)) .aux_sym_373))) (fun l => aux_sym_5003 u1 ev (aux_sym_8093 20) aux_sym_1247 (fun μ => up u1 (q (some (l, μ))) (Nat.zero_le 6))
          fun i => lo u1 (h i)) fun l => aux_sym_5003 u1 ev (aux_sym_8093 20) l1 (fun μ => c1 (l, μ)) fun i => lo u1 (h i)) (aux_sym_3346 u1 ev True), ?_⟩⟩
    simp [e, aux_lem_13016 fr]
  · convert sub_mem (D.I.mul_mem_left (C c) h.1) (sum_mem fun l (_ : l ∈ Finset.univ) => D.I.mul_mem_left (g l) (hc l)) using 1
    simp only [e, Option.elim, hγ, smul_eq_C_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_left_comm (g _)]
    ring
end
theorem aux_lem_29706 (fr : auxDef_12162) {κ d : ℕ} {u u' : aux_sym_2678 (κ + 1) d → aux_sym_7787} {μ : aux_sym_2678 (κ + 1) d} (m : ∑ i, (μ i : ℕ) = d) (o : u' μ ≠ 0)
    (s : ∀ i, u i = 0 → u' i = 0) (h : aux_sym_1602 (aux_sym_7649 u) ∣ aux_sym_1602 (aux_sym_7649 u')) : Associated (aux_sym_1602 (aux_sym_7649 u)) (aux_sym_1602 (aux_sym_7649 u')) := by
  obtain ⟨Q, q⟩ := h
  have f := (fr aux_sym_7787 κ d).2.2.2
  have z : aux_sym_1602 (aux_sym_7649 u') ≠ 0 := fun z => o (((f u').2.1 μ m).symm.trans (by rw [z]; rfl))
  have dg : (aux_sym_1602 (aux_sym_7649 u')).totalDegree ≤ (aux_sym_1602 (aux_sym_7649 u)).totalDegree := totalDegree_le_of_support_subset fun α m => by
    obtain ⟨ν, v1, v2⟩ := (f _).2.2 α m
    obtain rfl : α = Finsupp.equivFunOnFinite.symm fun i => (ν i.succ : ℕ) := Finsupp.ext v2
    rw [mem_support_iff, (f _).2.1 ν v1] at m ⊢
    exact mt (s ν) m
  rw [q] at z dg ⊢
  rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul z) (right_ne_zero_of_mul z)] at dg
  rw [totalDegree_eq_zero_iff_eq_C.1 (by omega : Q.totalDegree = 0)] at z ⊢
  exact associated_mul_unit_right _ _ ((Ne.isUnit (C_ne_zero.1 (right_ne_zero_of_mul z))).map C)
theorem aux_sym_10990 (par : AuxNs3165) (aux_sym_2907 : auxDef_12123) (pt : AuxNs189) (li : aux_sym_556) (ev : aux_sym_6202) (fr : auxDef_12162) : auxDef_8773 := fun M κ δ D k G ok h_step_7263 U u1 low => by
  obtain ⟨d, aux_sym_6987, e, n, u, a, μ, nd, p, μ1, μ2, h_step_31155⟩ := par M κ δ D k G ok
  obtain ⟨t, aux_sym_4982, C₀, ce⟩ := aux_sym_2907 M κ δ D k G ok
  have aux_sym_9054 := pt M κ δ D k G ok ((aux_le_lem_4708 40 k).trans h_step_7263) U low
  have le := ok.le
  have aux_sym_7954 : M ≤ k := by omega
  have h_step_8554 : κ ≤ M := by simpa using Fintype.card_le_of_embedding e
  have aux_sym_7933 : card (Fin (M + 1)) ≤ T 20 k := (Fintype.card_fin _).trans_le (aux_decl_769 1 0 (Le.add (.aux_decl_256 (aux_sym_8093 0)) .aux_sym_373))
  have l1 : κ + 1 ≤ T 20 k := aux_decl_769 1 0 (Le.add (.aux_decl_256 (aux_sym_8093 0)) .aux_sym_373)
  have aux_sym_2908 : M ≤ T 20 k := aux_sym_8093 20
  have h_step_42478 : δ ≤ T 20 k := aux_sym_8093 20
  have lt : t ≤ T 20 k := aux_decl_548 aux_sym_4982
  have g : ∀ {a b}, a ≤ T 20 k → b ≤ T 20 k → a + b ≤ G := fun h h' => (aux_decl_769 1 20 (Le.add (.aux_decl_256 h) (.aux_decl_256 h'))).trans h_step_7263
  have hf := fun N d u => ((fr aux_sym_7787 N d).1 u).1
  have nn : ∀ i, aux_sym_10453 k 1 U (n i) := fun i => aux_sym_212 u1 (aux_decl_548 ((nd i).trans aux_sym_6987))
    ((ev.2.2 _).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (aux_sym_62 u1)))
  have hw : ∀ p : Fin (M + 1) → auxDef_177, aux_sym_9554 U p → ∃ w : Fin (κ + 1 + 1) → auxDef_177, (∀ i, aux_sym_10453 k 2 U (w i)) ∧
      ∀ P, eval (fun i => (p i : aux_sym_7787)) (aux_decl_188 e (fun i => (n i : aux_sym_7787)) P) = eval (fun i => (w i : aux_sym_7787)) P := fun p h =>
    ⟨Fin.cons (p (e 0)) (Fin.cons (∑ i, n i * p i) fun j => p (e j.succ)), fun i => by
      refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => ?_) i) i <;> simp only [Fin.cons_zero, Fin.cons_succ]
      exacts [lo u1 (h _), aux_decl_262 u1 ev (aux_decl_548 aux_sym_7933) nn fun i => lo u1 (h i), lo u1 (h _)], fun P => (eval_sum_eq_lem_4 _ _ _ P).trans
        (congrArg (eval · P) (_root_.funext (Fin.cases (by simp) (Fin.cases (by simp) fun _ => by simp))))⟩
  obtain ⟨u', a1, a2, a3, aux_sym_6438⟩ := aux_eq_zero_lem_1297 u1 ev li aux_sym_9054 (fun _ => And.left) (j := 4) (aux_decl_548 (aux_decl_53 l1 aux_sym_6987))
    (fun _ : Unit => (aux_decl_188 e fun i => (n i : aux_sym_7787)).toLinearMap ∘ₗ aux_decl_311 _ d) (d := d) (g aux_sym_6987 (Nat.zero_le _)) (fun _ u => aux_lem_13700 _ _ (hf _ _ u))
    (fun x ⟨_, p, _, _, h, _, _, r, _⟩ => let ⟨w, aux_sym_3055, aux_sym_2416⟩ := hw p h; ⟨1, one_ne_zero, fun _ u q => ⟨_, aux_sym_5003 u1 ev l1 aux_sym_6987
      (fun i => up u1 (q i) zero_le_two) aux_sym_3055, by rw [one_mul, r]; exact (aux_sym_2416 _).trans (aux_lem_13016 fr _ _)⟩⟩)
    (fun _ => (p.key _ _ (hf _ _ u)).2 dvd_rfl) h_step_31155
  have as := aux_lem_29706 fr (u' := fun i => u' i) μ1 (by simp [a3]) (fun i o => by simp [aux_sym_6438 i o]) ((p.key _ _ (hf _ _ _)).1 (a2 ()))
  obtain ⟨a', aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := aux_sym_8427 u1 ev li aux_sym_9054 (fun _ => And.left) fr aux_sym_7954 l1 aux_sym_6987 _ (fun _ => aux_lem_13700 _ _) (isHomogeneous_X aux_sym_7787)
    (g aux_sym_6987 (aux_sym_10448 (by norm_num))) (fun x ⟨_, p, _, _, h, _, _, r, _⟩ => let ⟨w, aux_sym_3055, aux_sym_2416⟩ := hw p h
      ⟨w, p, 1, one_ne_zero, aux_sym_3055, h, r ▸ aux_sym_2416, fun i => by simp [r]⟩) id (fun _ => e 0) p.eq p.off
  choose f hF using fun i => (fr aux_sym_7787 M δ).2.1 _ (D.aux_sym_2222 i)
  have aux_sym_849 : D.F (e 0) ∉ D.I := fun m => aux_decl_390 e p.ind (aux_sym_340.aux_sym_94 D.prime D.hom D.aux_sym_2222 (two_pos.trans_le D.two).ne' D.maps D.nd
    ((bind₁_X_right D.F _).symm ▸ m))
  obtain ⟨f', c1, c2, aux_sym_10146⟩ := aux_sym_8427 u1 ev li aux_sym_9054 (fun _ => And.left) fr aux_sym_7954 aux_sym_2908 h_step_42478 (AlgHom.id _ _) (fun _ => id) D.aux_sym_2222 (g h_step_42478 h_step_42478)
    (fun x ⟨_, p, q, c, h, h', c0, r, r'⟩ => ⟨p, q, c, c0, fun i => lo u1 (h i), h', fun P => by rw [r]; rfl, congrFun r'⟩)
    Prod.fst Prod.snd (a := f) (fun g => by simp [hF, mul_comm]) (i := e 0) (by rwa [hF])
  obtain ⟨c, hc⟩ := aux_sym_340.aux_sym_215 D.prime D.hom D.aux_sym_2222 (F' := fun i => aux_sym_7649 fun μ => (f' (i, μ) : aux_sym_7787)) (fun _ => hf _ _ _) D.nd
    (fun i j => c2 (i, j)) aux_sym_849
  have c0 : c ≠ 0 := fun z => aux_sym_10146 (by simpa [z] using hc (e 0))
  choose g' d1 d2 using fun i => sum_mem_lem_31 u1 ev li aux_sym_9054 (fun _ => And.left) fr aux_sym_7954 h_step_42478 lt (g lt h_step_42478)
    (fun x ⟨_, p, _, _, h, _, _, r, _⟩ => ⟨p, h, r⟩) c1 c0 hc (ce i)
  let B := Sum.elim (fun i => (n i : auxDef_177)) (Sum.elim u' (Sum.elim a' (Sum.elim f' fun q : _ × _ => g' q.1 q.2)))
  have hB : ∀ i, aux_sym_10453 k 12 U (B i) := Sum.rec (fun i => up u1 (nn i) (by norm_num)) (Sum.rec (fun i => up u1 (a1 i) (by norm_num))
    (Sum.rec (fun i => up u1 (aux_sym_8407 i) (by norm_num)) (Sum.rec (fun i => up u1 (c1 i) (by norm_num)) fun q => d1 _ _)))
  obtain ⟨s, ε, hs⟩ : ∃ s, ∃ _ : Fin (M + 1) ⊕ aux_sym_2678 (κ + 1) d ⊕ Fin (M + 1) × aux_sym_2678 (κ + 1) d ⊕ Fin (M + 1) × aux_sym_2678 M δ ⊕
      Fin (M + 1) × Fin (M + 1) × aux_sym_2678 M t ≃ Fin s, M + δ + s + d + t ≤ T 30 k := ⟨_, Fintype.equivFin _, by
    have : _ ≤ T 25 k := aux_decl_548 (aux_decl_53 l1 aux_sym_6987)
    have : _ ≤ T 25 k := aux_decl_548 (aux_sym_251 aux_sym_7954 (aux_decl_53 l1 aux_sym_6987))
    have : _ ≤ T 25 k := aux_decl_548 (aux_sym_251 aux_sym_7954 (aux_decl_53 aux_sym_2908 h_step_42478))
    have : _ ≤ T 25 k := aux_sym_251 aux_sym_7954 (aux_sym_251 aux_sym_7954 (aux_decl_53 aux_sym_2908 lt))
    have : T 20 k ≤ T 25 k := aux_decl_548 le_rfl
    have : 9 * T 25 k ≤ T 30 k := aux_decl_769 1 25 (Le.mul .aux_sym_373 (.aux_decl_256 le_rfl))
    simp only [Fintype.card_sum]
    omega⟩
  refine ⟨⟨s, d, t, e, fun i => ε (.inl i), fun μ => ε (.inr (.inl μ)), fun i μ => ε (.inr (.inr (.inl (i, μ)))),
    fun i μ => ε (.inr (.inr (.inr (.inl (i, μ))))), fun i l μ => ε (.inr (.inr (.inr (.inr (i, l, μ))))), μ, μ1, μ2⟩, B ∘ ε.symm, hs,
    fun i => (hB _).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (aux_decl_769 2 37 (Le.pow (.aux_decl_256 le_rfl) .aux_sym_373) : T 37 k ^ 12 ≤ T 40 k))
      (zero_le_one.trans u1)), ?_, ?_, c, c0, fun i => ?_⟩
  · simp [B, a3]
  · unfold AuxStruct242.A
    simp only [AuxStruct242.H, Function.comp_def, Equiv.symm_apply_apply, B, Sum.elim_inl, Sum.elim_inr, SubringClass.coe_natCast]
    exact ⟨p.ind, as.irreducible p.aux_sym_4779, fun R m h => (p.key R m h).trans as.dvd_iff_dvd_left, aux_sym_6691, aux_sym_5404⟩
  · simp only [AuxStruct242.F, AuxStruct242.aux_sym_9224, Function.comp_def, Equiv.symm_apply_apply, B, Sum.elim_inl, Sum.elim_inr]
    exact ⟨hc i, d2 i⟩
end AuxNs3345.M.AuxNs6554

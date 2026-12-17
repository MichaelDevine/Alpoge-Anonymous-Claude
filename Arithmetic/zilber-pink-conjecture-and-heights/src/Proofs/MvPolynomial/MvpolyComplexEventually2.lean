import Proofs.MvPolynomial.MvpolyIdealLocalization11
import Proofs.MvPolynomial.MvpolyMatrixSubgroupEq2
import Proofs.Matrix.MatrixComplexFinsetMem2
import Proofs.MvPolynomial.MvpolySubmoduleLinearMap30

set_option autoImplicit false
noncomputable section
namespace AuxNs5875.T
open MvPolynomial Filter Topology Set Function aux_sym_6671 aux_sym_6671.aux_sym_2902.aux_sym_6279 AuxNs1671 AuxNs1671.AuxNs6218 AuxNs1671.T AuxNs1671.M aux_sym_4729.U
open aux_sym_9078 (aux_sym_5591 aux_sym_3628)
open aux_sym_9078.F (aux_sym_223 aux_sym_4243 AuxNs504 aux_sym_138)
open aux_sym_2832 (co aux_sym_10858 AuxNs3229 DetComplexDerivStruct)
open AuxNs1671.AuxNs2628 (aux_lem_7253 aux_lem_29024 aux_lem_28525 aux_lem_28682)

variable {g r j M M' : ℕ} {B : AuxNs6218 g} {B' : AuxNs6218 (g * j)} {e : Fin j × Fin B.D.n ≃ Fin B'.D.n} {κ κ' : Type} [Fintype κ] [Fintype κ']
  {θ : aux_sym_3583 B.D.n ℝ → κ → ℂ} {θ' : aux_sym_3583 B'.D.n ℝ → κ' → ℂ}
abbrev aux_sym_861 (B : AuxNs6218 g) (r j : ℕ) : Set (Fin j → B.P r) := univ.pi fun _ => B.X r
variable (M θ) in
abbrev aux_sym_5665 (p : Fin j → B.P r) (c : Fin j → aux_sym_2832.aux_sym_3063 g r M × κ) : ℂ := ∏ i, aux_sym_2838 (co M) θ (p i) (c i)
theorem of_complex_prod_lem_3 {A ι : Type} {φ : A → ι → ℂ} {p q : Fin j → A} {c : Fin j → ι} (n : ∏ i, φ (q i) (c i) ≠ 0)
    (h : aux_sym_5591 (fun c : Fin j → ι => ∏ i, φ (p i) (c i)) fun c => ∏ i, φ (q i) (c i)) (i) : aux_sym_5591 (φ (p i)) (φ (q i)) :=
  have n' := aux_lem_28682 h n
  aux_lem_28525 (Finset.prod_ne_zero_iff.1 n' i (Finset.mem_univ i)) (Finset.prod_ne_zero_iff.1 n i (Finset.mem_univ i)) (funext fun t =>
    (prod_eq_of_complex_lem_10 n' i t).symm.trans ((aux_sym_2832.C.aux_lem_30461 h c _).symm.trans (prod_eq_of_complex_lem_10 n i t)))
theorem continuous_lem_8 : Continuous (aux_sym_3452 (r := r) e) := by
  have u : Continuous fun (p : Fin j → B.P r) i => (p i).1 := continuous_pi fun i => (continuous_apply i).fst
  have v : Continuous fun p : Fin j → B.P r => aux_sym_4729.U.aux_sym_3452 e fun i => (p i).2 :=
    continuous_pi fun t => (continuous_apply (e.symm t).2).comp (continuous_apply (e.symm t).1).snd
  exact ((continuous_lem_9 j).comp u).prodMk v
variable (a : AuxStruct182) (x : AuxStruct44) (aux_sym_9569 : aux_sym_4729.U.aux_sym_4191 e) (L : aux_sym_8736 B r M θ) (L' : aux_sym_8736 B' (r * j) M' θ') {p q : Fin j → B.P r}
include L in
theorem aux_sym_1718 : ∃ 𝒯, aux_sym_9078.F.AuxNs400 (aux_sym_861 B r j) (aux_sym_5665 M θ) 𝒯 :=
  AuxNs3972.aux_decl_200 L.mod.choose_spec (Y := aux_sym_861 B r j) (π := id) (fun _ u i => u i trivial) fun p u => ⟨p, fun i _ => u i, rfl⟩
include L in
theorem aux_iff_lem_854 (u : p ∈ aux_sym_861 B r j) (v : q ∈ aux_sym_861 B r j) : aux_sym_5591 (aux_sym_5665 M θ p) (aux_sym_5665 M θ q) ↔ ∀ i, q i ∈ aux_sym_1032 M {p i} := by
  refine ⟨fun h i => ?_, fun h => AuxNs3972.aux_sym_187 (u := fun i => aux_sym_2838 (co M) θ (p i)) (v := fun i => aux_sym_2838 (co M) θ (q i)) fun i =>
    (L.sep _ (u i trivial) _ (v i trivial)).2 (h i)⟩
  obtain ⟨c, n⟩ := ne_iff.1 ((aux_sym_1718 L).choose_spec.ne q v)
  exact (L.sep _ (u i trivial) _ (v i trivial)).1 (of_complex_prod_lem_3 n h i)
include a
include aux_sym_9569 in
theorem aux_sym_208 : MapsTo (aux_sym_3452 e) (aux_sym_861 B r j) (B'.X (r * j)) :=
  fun _ u => ⟨aux_sym_2832.aux_sym_604.aux_mem_lem_1202 j _ fun i => (u i trivial).1, (aux_sym_9569.2.1 _).2 fun i => (u i trivial).2⟩
include x
theorem aux_sym_165 {p q : B.P r} (u : p ∈ B.X r) : q ∈ aux_sym_1032 M {p} → q ∈ B.X r := by
  rintro ⟨γ, v, δ, w, _, rfl, rfl⟩
  exact aux_sym_5080 a x (aux_sym_2832.aux_sym_9218 a.l v) w u
include L in
theorem e2 (W) : aux_sym_9054 e M W = aux_sym_1254 (aux_sym_861 B r j) (aux_sym_5665 M θ) (aux_sym_3452 e) W :=
  Set.ext fun q => ⟨fun ⟨p, u, v⟩ => have o : q ∈ aux_sym_861 B r j := fun i _ => aux_sym_165 a x (u i).1 (u i).2
      ⟨o, p, fun i _ => (u i).1, (aux_iff_lem_854 L (fun i _ => (u i).1) o).2 fun i => (u i).2, v⟩,
    fun ⟨o, p, u, v, w⟩ => ⟨p, fun i => ⟨u i trivial, (aux_iff_lem_854 L u o).1 v i⟩, w⟩⟩
include L in
theorem aux_sym_8427 (u : p ∈ aux_sym_861 B r j) {c} (n : aux_sym_5665 M θ p c ≠ 0) : ∃ K ⊆ aux_sym_861 B r j, IsCompact K ∧ ∀ᶠ u in 𝓝 (aux_sym_138 (aux_sym_5665 M θ) c p),
    ∀ z ∈ aux_sym_861 B r j, aux_sym_5665 M θ z c ≠ 0 → aux_sym_138 (aux_sym_5665 M θ) c z = u → ∃ q ∈ K, aux_sym_5591 (aux_sym_5665 M θ q) (aux_sym_5665 M θ z) := by
  obtain ⟨m0, aux_sym_9946, ⟨_, _, aux_sym_1573⟩, _, b⟩ := L.aux_sym_5807
  have aux_sym_9404 := a.b.aux_sym_9596 g r M _ _ aux_sym_1573
  choose K aux_sym_5336 aux_sym_5555 aux_sym_3657 using fun i => AuxNs1671.AuxNs2628.aux_sym_8427 x aux_sym_9404 b m0 aux_sym_9946 (u i trivial) (Finset.prod_ne_zero_iff.1 n i (Finset.mem_univ i))
  refine ⟨univ.pi K, pi_mono fun i _ => aux_sym_5336 i, isCompact_univ_pi aux_sym_5555, (eventually_all.2 fun i =>
    ((continuous_pi fun t => continuous_apply (update c i t)).tendsto' _ _ (funext (prod_eq_of_complex_lem_10 n i))).eventually (aux_sym_3657 i)).mono ?_⟩
  rintro _ y z v w rfl
  choose q aux_sym_1323 _ aux_sym_1492 using fun i => aux_mem_lem_1600 a (aux_sym_5336 i) (y i _ (v i trivial) (Finset.prod_ne_zero_iff.1 w i (Finset.mem_univ i))
    (funext (prod_eq_of_complex_lem_10 w i)).symm)
  exact ⟨q, fun i _ => aux_sym_1323 i, (aux_iff_lem_854 L (fun i _ => aux_sym_5336 i (aux_sym_1323 i)) v).2 aux_sym_1492⟩
include aux_sym_9569 L'
theorem aux_decl_150 {Z} (s : Z ⊆ aux_sym_861 B r j) : aux_sym_1032 M' (aux_sym_3452 e '' Z) = up (B'.X _) (aux_sym_2838 (co M') θ') (aux_sym_3452 e) Z :=
  Set.ext fun w => ⟨fun ⟨γ, u, δ, v, _, ⟨p, m, y⟩, z⟩ => have o : w ∈ aux_sym_1032 M' {aux_sym_3452 e p} := ⟨γ, u, δ, v, _, y.symm, z⟩
      have t := aux_sym_208 a aux_sym_9569 (s m)
      ⟨aux_sym_165 a x t o, p, m, (L'.sep _ t _ (aux_sym_165 a x t o)).2 o⟩,
    fun ⟨u, p, m, v⟩ => aux_subset_lem_64 (singleton_subset_iff.2 (mem_image_of_mem _ m)) ((L'.sep _ (aux_sym_208 a aux_sym_9569 (s m)) _ u).1 v)⟩
theorem aux_decl_224 (l1 : finrankDef_40) (aux_sym_6869 : AuxNs4059) : aux_sym_223 (B'.X _) (aux_sym_4243 (aux_sym_2838 (co M') θ')) (up (B'.X _) (aux_sym_2838 (co M') θ') (aux_sym_3452 e) (aux_sym_861 B r j)) := by
  obtain ⟨-, aux_sym_2756, ⟨k, hk⟩, -⟩ := aux_sym_6869 g r j B B' e aux_sym_9569
  refine aux_sym_9434.2 ⟨fun _ u => u.1, fun w u n => by_contra fun z => ?_⟩
  obtain ⟨_, -, p, m, -⟩ : (up (B'.X _) (aux_sym_2838 (co M') θ') (aux_sym_3452 e) (aux_sym_861 B r j)).Nonempty := by_contra fun y =>
    z ⟨0, 1, isHomogeneous_one _ _, fun q v => (y ⟨q, v⟩).elim, (map_one _).trans_ne one_ne_zero⟩
  obtain ⟨o, v⟩ := ((l1 _ _ B').2 k _).1 ((hk _).2 ⟨aux_sym_208 a aux_sym_9569 m, p, rfl⟩)
  have := (L'.alg k _ o).1.1
  rw [show aux_sym_179 k (aux_sym_3452 e p) = aux_sym_3452 e '' aux_sym_861 B r j from Set.ext fun t => ((v t).trans (hk t)).trans
    ⟨fun ⟨s, q, y⟩ => ⟨q, fun i _ => (aux_sym_2756 q).1 (y ▸ s) i, y⟩, fun ⟨q, s, y⟩ => ⟨y ▸ aux_sym_208 a aux_sym_9569 s, q, y⟩⟩, aux_decl_150 a x aux_sym_9569 L' subset_rfl] at this
  exact z ((aux_sym_9434.1 this).2 w u n)
include L
theorem aux_decl_305 (aux_sym_3308 : M ∣ M') (u : p ∈ aux_sym_861 B r j) : ∃ (m : ℕ) (μ : (Fin j → B.P r) → ℂ), μ p ≠ 0 ∧ ∀ i, ∃ Q : MvPolynomial _ ℂ,
    Q.IsHomogeneous m ∧ ∀ q ∈ aux_sym_861 B r j, eval (aux_sym_2838 (co M') θ' (aux_sym_3452 e q)) Q = μ q * aux_sym_5665 M θ q i := by
  have aux_sym_1749 := aux_sym_2832.aux_sym_604.aux_lem_23763 a.b.hB1
  obtain ⟨-, aux_sym_9946, -, _, b⟩ := L.aux_sym_5807
  obtain ⟨m0', -, ⟨_, _, aux_sym_8178⟩, _, b'⟩ := L'.aux_sym_5807
  obtain ⟨ι, hι⟩ := (aux_sym_1749 g r j M).2 M' m0' aux_sym_3308
  choose μ n q hq using complex_ne_zero_lem_77 a aux_sym_1749 m0' (dvd_trans (by norm_num) aux_sym_8178.aux_sym_5190.2.1) j (fun i => (p i).1) fun i => (u i trivial).1
  choose c₀ n₀ using fun i => ne_iff.1 (b.model.ne _ (u i trivial).2)
  obtain ⟨⟨i₁, i₂⟩, n₁⟩ := ne_iff.1 (L'.mod.choose_spec.ne _ (aux_sym_208 a aux_sym_9569 u))
  obtain ⟨l, -, aux_sym_4002⟩ := b.full
  obtain ⟨_ | l', aux_sym_7933, h_step_11341⟩ := b'.full
  · exact absurd aux_sym_7933 (lt_irrefl _)
  refine ⟨j + l, fun t => θ' (aux_sym_3452 e t).2 i₂ ^ j * co M' (aux_sym_3452 e t).1 i₁ ^ l * ∏ i, μ i (fun i => (t i).1) * θ (t i).2 (c₀ i) ^ l',
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ (right_ne_zero_of_mul n₁)) (pow_ne_zero _ (left_ne_zero_of_mul n₁)))
      (Finset.prod_ne_zero_iff.2 fun i _ => mul_ne_zero (n i) (pow_ne_zero _ (n₀ i))), fun c => ?_⟩
  obtain ⟨F, f1, f2⟩ := (aux_lem_276 x aux_sym_9946 j _ e aux_sym_9569).1 _ (fun i y => θ y (c₀ i) ^ l' * θ y (c i).2) fun i => (aux_sym_4002 (l' + 1) _).2
    ⟨_, (isHomogeneous_X_pow (c₀ i) l').mul (isHomogeneous_X ℂ (c i).2), fun _ _ => by simp⟩
  obtain ⟨R, r1, r2⟩ := (h_step_11341 l F).1 ⟨f1.1, fun γ v => mul_comm l _ ▸ f1.2 γ (aux_sym_10111 x.lv _ aux_sym_3308 v)⟩
  obtain ⟨G, g1, g2⟩ := aux_sym_287 {()} (fun _ => ∏ i, .X (q i (ι (c i).1))) (fun _ => R) (m := j) (fun _ _ => ⟨by
    simpa using IsHomogeneous.prod Finset.univ (fun i => .X (q i (ι (c i).1))) (fun _ => 1) fun i _ => isHomogeneous_X ℂ _, r1⟩) i₁ i₂
  refine ⟨G, g1, fun t v => (g2 _ _).trans ((congrArg _ ?_).trans (mul_assoc _ _ _).symm)⟩
  rw [Finset.sum_singleton, map_prod, ← r2 _ (aux_sym_208 a aux_sym_9569 v).2, show F (aux_sym_3452 e t).2 = _ from f2 fun i => (t i).2, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by
    rw [eval_X, show co M' (aux_sym_3452 e t).1 _ = _ from hq i _ (fun i => (t i).1) fun i => (v i trivial).1, ← hι, AuxNs6218.aux_sym_2838]; ring
theorem fin {W} (c : aux_sym_223 (B'.X _) (aux_sym_4243 (aux_sym_2838 (co M') θ')) W) : ∃ 𝒞 : Set (Set (B'.P (r * j))), 𝒞.Finite ∧
    (∀ Y ∈ 𝒞, aux_sym_223 (B'.X _) (aux_sym_4243 (aux_sym_2838 (co M') θ')) Y ∧ aux_sym_9078.F.dim (B'.X _) (aux_sym_4243 (aux_sym_2838 (co M') θ')) Y = aux_sym_9078.F.dim (B'.X _) (aux_sym_4243 (aux_sym_2838 (co M') θ')) W) ∧
      ∀ q ∈ aux_sym_861 B r j, q ∈ aux_sym_1254 (aux_sym_861 B r j) (aux_sym_5665 M θ) (aux_sym_3452 e) W ↔ aux_sym_3452 e q ∈ ⋃₀ 𝒞 := by
  have aux_sym_1749 := aux_sym_2832.aux_sym_604.aux_lem_23763 a.b.hB1
  have aux_sym_9946 := L.aux_sym_5807.2.1
  obtain ⟨m0', -, ⟨_, _, aux_sym_8178⟩, _, b'⟩ := L'.aux_sym_5807
  have mb' := a.b.aux_sym_9596 _ (r * j) M' _ _ aux_sym_8178
  have s := (aux_sym_9434.1 c).1
  refine ⟨{Y | (∃ γ, AuxNs3229 γ ∧ ∃ δ ∈ B'.D.aux_sym_5807 1, Y = aux_sym_192 γ δ '' W) ∧ ∀ q ∈ aux_sym_861 B r j, aux_sym_3452 e q ∈ Y → q ∈ aux_sym_1254 (aux_sym_861 B r j) (aux_sym_5665 M θ) (aux_sym_3452 e) W},
    (aux_lem_31271 a m0' x mb' b' c).subset fun _ u => u.1, ?_, fun q u => ⟨fun ⟨_, p, v, w, m⟩ => ?_, fun ⟨Y, y, m⟩ => y.2 q u m⟩⟩
  · rintro _ ⟨⟨γ, u, δ, v, rfl⟩, -⟩
    obtain ⟨t1, -, -, -, t2⟩ := (a.G.f.aux_sym_1742 _ _ _ _ (aux_decl_489 a x mb' b' u v)).2 W c
    rw [show aux_sym_192 γ δ '' W = aux_sym_9078.F.aux_sym_4418 (fun p z => p ∈ B'.X _ ∧ z = aux_sym_192 γ δ p) W from Set.ext fun z => exists_congr fun p =>
      and_congr_right fun m => ⟨fun y => ⟨s m, y.symm⟩, fun y => y.2.symm⟩]
    exact ⟨t1, congrArg sSup t2⟩
  · choose γ g1 δ d1 y aux_sym_2778 y2 using (aux_iff_lem_854 L v u).1 w
    have g2 := fun i => aux_sym_2832.aux_sym_9218 a.l (g1 i)
    obtain ⟨β, aux_sym_8407, aux_sym_6691⟩ := matrix_eq_lem_11 a aux_sym_1749 j γ g2
    obtain ⟨η, h1, h2⟩ := (aux_lem_276 x aux_sym_9946 j _ e aux_sym_9569).2 δ d1
    have aux_sym_10218 : ∀ t ∈ aux_sym_861 B r j, aux_sym_192 β η (aux_sym_3452 e t) = aux_sym_3452 e fun i => aux_sym_192 (γ i) (δ i) (t i) := fun t o =>
      Prod.ext (aux_sym_6691 _ fun i => (o i trivial).1) (h2 fun i => (t i).2)
    refine ⟨_, ⟨⟨β, aux_sym_8407, η, aux_sym_10111 x.lv _ (one_dvd _) h1, rfl⟩, fun t o ⟨z, aux_sym_7014, aux_sym_619⟩ => ?_⟩, _, m,
      (aux_sym_10218 p v).trans (congrArg _ (funext fun i => by rw [y2 i, aux_sym_2778 i]; rfl))⟩
    have o' : (fun i => aux_sym_192 (γ i)⁻¹ (δ i)⁻¹ (t i)) ∈ aux_sym_861 B r j := fun i _ => aux_sym_5080 a x (aux_sym_2832.aux_lem_7420 a.l (g2 i)) (inv_mem (d1 i)) (o i trivial)
    refine ⟨o, _, o', aux_lem_7253 ((aux_iff_lem_854 L o o').2 fun i => ⟨_, inv_mem (g1 i), _, inv_mem (d1 i), _, rfl, rfl⟩), ?_⟩
    rw [← aux_lem_25809 a aux_sym_8407 η (aux_sym_208 a aux_sym_9569 o'), aux_sym_10218 _ o', show (fun i => aux_sym_192 (γ i) (δ i) _) = t from funext fun i => by
      simpa only [inv_inv] using aux_lem_25809 a (aux_sym_2832.aux_lem_7420 a.l (g2 i)) (δ i)⁻¹ (o i trivial), ← aux_sym_619, aux_lem_25809 a aux_sym_8407 η (s aux_sym_7014)]
    exact aux_sym_7014
theorem aux_sym_3836 (l1 : finrankDef_40) (aux_sym_6869 : AuxNs4059) (aux_sym_3308 : M ∣ M') : aux_sym_8690 (aux_sym_861 B r j) (B'.X _) (aux_sym_5665 M θ) (aux_sym_2838 (co M') θ') (aux_sym_3452 e) :=
  ⟨aux_sym_1718 L, L'.mod, aux_sym_208 a aux_sym_9569, aux_decl_224 a x aux_sym_9569 L' l1 aux_sym_6869, fun _ => aux_decl_305 a x aux_sym_9569 L L' aux_sym_3308, fun _ => fin a x aux_sym_9569 L L',
    ⟨fun c => continuousOn_finsetProd _ fun i _ => (AuxNs1671.AuxNs2628.continuous_lem_101 a x L.aux_sym_5807.2.2.2.choose_spec (c i)).comp
      (continuous_apply i).continuousOn fun _ u => u i trivial,
    fun c => (AuxNs1671.AuxNs2628.continuous_lem_101 a x L'.aux_sym_5807.2.2.2.choose_spec c).comp continuous_lem_8.continuousOn (aux_sym_208 a aux_sym_9569)⟩, fun _ u _ => aux_sym_8427 a x L u⟩
omit aux_sym_9569 L L'
theorem aux_lem_24949 (l1 : finrankDef_40) (aux_sym_6869 : AuxNs4059) : complexProdDef_9 := by
  intro g r j B B' e aux_sym_9569 M M' κ κ' _ _ θ θ' aux_sym_3308 L L'
  have h := aux_sym_3836 a x aux_sym_9569 L L' l1 aux_sym_6869 aux_sym_3308
  have aux_sym_9054 : AuxNs313 := fun _ _ _ _ => Z.A.aux_lem_10846
  refine ⟨fun Z c => ?_, fun W s o => ?_⟩
  · rw [aux_decl_150 a x aux_sym_9569 L' (aux_sym_9434.1 c).1]
    exact h.aux_lem_6819 c
  · rw [aux_decl_150 a x aux_sym_9569 L' subset_rfl] at s
    rw [e2 a x L]
    exact ⟨h.aux_lem_10520 a.G aux_sym_9054 o s, h.aux_eq_lem_2097 a.G aux_sym_9054 o s⟩
end AuxNs5875.T

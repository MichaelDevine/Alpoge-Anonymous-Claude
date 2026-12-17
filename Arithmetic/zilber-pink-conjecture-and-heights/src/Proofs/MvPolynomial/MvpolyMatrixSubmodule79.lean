import Proofs.MvPolynomial.MvpolyMatrixRingHomEq23
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleLt3

set_option autoImplicit false
noncomputable section
namespace AuxNs1671.J
open Matrix Complex Filter Topology aux_sym_6671 aux_sym_6671.N aux_sym_6671.N.MatrixDetNs5 aux_sym_6671.aux_sym_2902.aux_sym_6279 AuxNs6218 AuxNs1671.N Metric MvPolynomial
open aux_sym_9078 (aux_sym_3628 aux_sym_5591 mvpolyComplexDistDef_12)
open aux_sym_2832 (aux_sym_2836 aux_sym_6586)
open aux_sym_6671.N.AuxNs1064 (aux_sym_283 aux_sym_10726)
variable {g r M : ℕ} {B : AuxNs6218 g} {α α' β : Type}

def aux_sym_8407 (T : aux_sym_3628 (g + g + (r + r))) : aux_sym_3628 (g + r) := T.submatrix (aux_sym_6586 g r g r ∘ .inl) (aux_sym_6586 g r g r ∘ .inl)
def aux_sym_6691 (T : aux_sym_3628 (g + g + (r + r))) : aux_sym_3628 (g + r) := T.submatrix (aux_sym_6586 g r g r ∘ .inr) (aux_sym_6586 g r g r ∘ .inr)
theorem aux_eq_lem_6378 (s T : aux_sym_3628 (g + r)) : aux_sym_8407 (aux_sym_2836 s T) = s := by ext i j; simp [aux_sym_2836, aux_sym_8407]
theorem aux_eq_lem_15091 (s T : aux_sym_3628 (g + r)) : aux_sym_6691 (aux_sym_2836 s T) = T := by ext i j; simp [aux_sym_2836, aux_sym_6691]
def linearMapComplexDef_38 : (aux_sym_3628 (g + r) × aux_sym_3628 (g + r)) →ₗ[ℂ] aux_sym_3628 (g + g + (r + r)) where
  toFun p := aux_sym_2836 p.1 p.2
  map_add' p q := by
    ext i j
    obtain ⟨i | i, rfl⟩ := (aux_sym_6586 g r g r).surjective i <;> obtain ⟨j | j, rfl⟩ := (aux_sym_6586 g r g r).surjective j <;> simp [aux_sym_2836]
  map_smul' c p := by
    ext i j
    obtain ⟨i | i, rfl⟩ := (aux_sym_6586 g r g r).surjective i <;> obtain ⟨j | j, rfl⟩ := (aux_sym_6586 g r g r).surjective j <;> simp [aux_sym_2836]
open Classical in
def auxDef_12874 (θ : aux_sym_3628 (g + r) → α → ℂ) (T : aux_sym_3628 (g + g + (r + r))) (o : Option (α × α)) : ℂ :=
  o.elim (if T = aux_sym_2836 (aux_sym_8407 T) (aux_sym_6691 T) then 0 else 1) fun i => θ (aux_sym_8407 T) i.1 * θ (aux_sym_6691 T) i.2
theorem eq_of_complex_lem_1021 {θ : aux_sym_3628 (g + r) → α → ℂ} {𝔊 h_step_50903} (h : aux_sym_2850 θ 𝔊) (h' : aux_sym_2850 θ h_step_50903) : aux_sym_2850 (auxDef_12874 θ) {T | ∃ s ∈ 𝔊, ∃ p ∈ h_step_50903, T = aux_sym_2836 s p} := by
  obtain ⟨K, κ, _, Λ, A, c₀, 𝔉, c, F, h, s⟩ := h
  obtain ⟨K', κ', _, Λ', A', h_step_49064, h_step_26666, c', F', h', s'⟩ := h'
  let f : (Fin (K + K') → ℂ) →ₗ[ℂ] _ := LinearMap.funLeft ℂ ℂ (Fin.castAdd K')
  let f' : (Fin (K + K') → ℂ) →ₗ[ℂ] _ := LinearMap.funLeft ℂ ℂ (Fin.natAdd K)
  refine ⟨K + K', κ ⊕ κ', inferInstance, linearMapComplexDef_38 ∘ₗ (Λ ∘ₗ f).prod (Λ' ∘ₗ f'), aux_decl_561 (A ∘ₗ f) (A' ∘ₗ f'), Sum.elim c₀ h_step_49064,
    {ζ | f ζ ∈ 𝔉 ∧ f' ζ ∈ h_step_26666}, max c c', fun q o => o.elim 0 fun i => F (q ∘ Fin.castAdd K') i.1 * F' (q ∘ Fin.natAdd K) i.2,
    ⟨⟨fun ζ z i j => ?_, fun ζ z => Sum.rec (h.int.2 _ fun _ => z _) (h'.int.2 _ fun _ => z _)⟩,
      fun ζ => (IsSymm.fromBlocks (h.aux_sym_4960 _) transpose_zero (h'.aux_sym_4960 _)).submatrix _, fun ζ u ζ' v e => ?_, fun ζ m => ?_, fun ζ => ?_,
      fun q m o => o.rec (zero_mem _) fun i => mul_mem (mem_of_complex_lem_88 _ h.aux_sym_5420 (fun _ m => m.1) q m i.1) (mem_of_complex_lem_88 _ h'.aux_sym_5420 (fun _ m => m.2) q m i.2)⟩,
    ?_⟩
  · have u := h.int.1 (f ζ) fun _ => z _
    have v := h'.int.1 (f' ζ) fun _ => z _
    change aux_sym_2836 (Λ (f ζ)) (Λ' (f' ζ)) i j ∈ _
    obtain ⟨i | i, rfl⟩ := (aux_sym_6586 g r g r).surjective i <;> obtain ⟨j | j, rfl⟩ := (aux_sym_6586 g r g r).surjective j <;>
      simp only [aux_sym_2836, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
    exacts [u i j, zero_mem _, zero_mem _, v i j]
  · obtain ⟨e1, e2⟩ := aux_eq_lem_14366 e
    exact funext (Fin.addCases (congrFun (h.inj (funext fun k => congrFun u (.inl k)) (funext fun k => congrFun v (.inl k)) e1))
      (congrFun (h'.inj (funext fun k => congrFun u (.inr k)) (funext fun k => congrFun v (.inr k)) e2)))
  · obtain ⟨u1, aux_sym_8753⟩ := h.box _ m.1
    obtain ⟨v1, v2⟩ := h'.box _ m.2
    exact ⟨funext (Sum.rec (congrFun u1) (congrFun v1)), Fin.addCases (fun j => ⟨(aux_sym_8753 j).1, (aux_sym_8753 j).2.trans (le_max_left _ _)⟩)
      fun j => ⟨(v2 j).1, (v2 j).2.trans (le_max_right _ _)⟩⟩
  · obtain ⟨u, u0, u1⟩ := h.par (f ζ)
    obtain ⟨v, v0, v1⟩ := h'.par (f' ζ)
    refine ⟨u * v, mul_ne_zero u0 v0, funext fun o => ?_⟩
    change auxDef_12874 θ (aux_sym_2836 (Λ (f ζ)) (Λ' (f' ζ))) o = _
    rw [auxDef_12874, aux_eq_lem_6378, aux_eq_lem_15091, if_pos rfl, u1, v1]
    exact o.rec (mul_zero _).symm fun i => mul_mul_mul_comm _ _ _ _
  · rintro _ ⟨p, m, p', m', rfl⟩
    obtain ⟨ζ, z, rfl⟩ := s m
    obtain ⟨ζ', z', rfl⟩ := s' m'
    have e1 : f (Fin.addCases ζ ζ') = ζ := funext fun j => by simp [f]
    have e2 : f' (Fin.addCases ζ ζ') = ζ' := funext fun j => by simp [f']
    exact ⟨Fin.addCases ζ ζ', ⟨e1.symm ▸ z, e2.symm ▸ z'⟩, congrArg₂ aux_sym_2836 (congrArg Λ e1) (congrArg Λ' e2)⟩
section
variable {D D' E : AuxStruct54} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} (q : aux_sym_2902.auxDef_688 e)
include q
theorem of_complex_lem_254 {a b x y x' y'} (u : complexDef_122 E (aux_sym_6869 ℂ e (a, b)) (aux_sym_5035 e x x') (aux_sym_5035 e y y')) : complexDef_122 D a x y ∧ complexDef_122 D' b x' y' := by
  have v := u.2
  rw [complex_eq_lem_518 q, aux_eq_lem_7802, aux_eq_lem_7802, aux_eq_lem_2886, aux_eq_lem_2964, aux_eq_lem_2886, aux_iff_lem_1301] at v
  exact ⟨⟨((aux_iff_lem_1557 q _ _).1 u.1).1, v.1⟩, ((aux_iff_lem_1557 q _ _).1 u.1).2, v.2⟩
theorem eq_of_complex_lem_513 (aux_sym_1524 : N.auxDef_11238) {θ : aux_sym_3583 D.n ℝ → α → ℂ} {θ' : aux_sym_3583 D'.n ℝ → α' → ℂ} {𝔊 h_step_50903} (h : AuxNs399 θ 𝔊) (h' : AuxNs399 θ' h_step_50903) :
    AuxNs399 (aux_sym_2902.aux_sym_2838 e θ θ') {y | ∃ a ∈ 𝔊, ∃ b ∈ h_step_50903, y = aux_sym_5035 e a b} := by
  obtain ⟨K, κ, _, x₀, G, Z, A, 𝔉, c, F, h, s⟩ := h
  obtain ⟨K', κ', _, x₁, G', Z', A', h_step_26666, c', F', h', s'⟩ := h'
  let f : (Fin (K + K') → ℂ) →ₗ[ℂ] _ := LinearMap.funLeft ℂ ℂ (Fin.castAdd K')
  let f' : (Fin (K + K') → ℂ) →ₗ[ℂ] _ := LinearMap.funLeft ℂ ℂ (Fin.natAdd K)
  obtain ⟨b, aux_sym_3389, aux_sym_8407, aux_sym_6691⟩ : ∃ b : ℝ, 0 ≤ b ∧ c ≤ b ∧ c' ≤ b := ⟨max 0 (max c c'), by simp, by simp, by simp⟩
  have m0 := (aux_iff_lem_1557 q _ _).2 ⟨h.mem, h'.mem⟩
  have t := fun ζ m ζ' m' => complex_lem_315 q (h.box ζ m).2.2.2 (h'.box ζ' m').2.2.2
  have aux_sym_9551 := fun ζ m ζ' m' => aux_sym_10726 aux_sym_1524 m0 (complex_lem_355 q (h.aut _) (h'.aut _)) (t ζ m ζ' m')
  refine ⟨K + K', κ ⊕ κ', inferInstance, aux_sym_5035 e x₀ x₁, fun ζ => aux_sym_6869 ℂ e (G (f ζ), G' (f' ζ)), linearMapDef_122 ℂ e ∘ₗ (Z ∘ₗ f).prod (Z' ∘ₗ f'),
    aux_decl_561 (A ∘ₗ f) (A' ∘ₗ f'), {ζ | f ζ ∈ 𝔉 ∧ f' ζ ∈ h_step_26666}, b, fun q i => F (q ∘ Fin.castAdd K') i.1 * F' (q ∘ Fin.natAdd K) i.2,
    ⟨m0, ⟨fun ζ z => aux_lem_18046 (P := (· ∈ (⊥ : Subring ℂ))) (h.int.1 _ fun _ => z _) (h'.int.1 _ fun _ => z _),
      fun ζ z => Sum.rec (h.int.2 _ fun _ => z _) (h'.int.2 _ fun _ => z _)⟩,
      fun _ _ ζ p => complex_of_subalgebra_lem (h.pm _ _ _ fun _ => p _) (h'.pm _ _ _ fun _ => p _), fun ζ => complex_lem_355 q (h.aut _) (h'.aut _),
      fun ζ t e => ?_, fun ζ m => ?_, fun p m => ?_, fun q m i => mul_mem (mem_of_complex_lem_88 _ h.aux_sym_5420 (fun _ m => m.1) q m i.1)
        (mem_of_complex_lem_88 _ h'.aux_sym_5420 (fun _ m => m.2) q m i.2)⟩, ?_⟩
  · change _ = E.e2 (aux_sym_5035 _ (Z (f t)) (Z' (f' t))) * _
    rw [complex_eq_lem_179 q, ← map_mul, Prod.mk_mul_mk, ← h.add _ _ (funext fun k => congrFun e (.inl k)),
      ← h'.add _ _ (funext fun k => congrFun e (.inr k)), map_add, map_add]
  · obtain ⟨u1, aux_sym_8753, aux_sym_10939, -⟩ := h.box _ m.1
    obtain ⟨v1, v2, v3, -⟩ := h'.box _ m.2
    rw [aux_sym_9551 _ m.1 _ m.2]
    refine ⟨Fin.addCases (fun j => ⟨(u1 j).1, (u1 j).2.trans aux_sym_8407⟩) fun j => ⟨(v1 j).1, (v1 j).2.trans aux_sym_6691⟩,
      Sum.rec (fun k => (aux_sym_8753 k).trans aux_sym_8407) fun k => (v2 k).trans aux_sym_6691, ?_, t _ m.1 _ m.2⟩
    change ‖aux_sym_5035 e (Z (f ζ)) (Z' (f' ζ)) + (2 * I) • aux_sym_135 (aux_sym_5035 e _ _)‖ ≤ b
    rw [aux_eq_lem_7802, aux_eq_lem_10558, aux_eq_lem_7112]
    exact (pi_norm_le_iff_of_nonneg aux_sym_3389).2 (aux_lem_18046 (P := (‖·‖ ≤ b)) (fun i => (norm_le_pi_norm _ i).trans (aux_sym_10939.trans aux_sym_8407))
      fun i => (norm_le_pi_norm _ i).trans (v3.trans aux_sym_6691))
  · rw [aux_sym_9551 _ m.1 _ m.2]
    filter_upwards [f.continuous_of_finiteDimensional.continuousAt.eventually (h.loc _ m.1),
      f'.continuous_of_finiteDimensional.continuousAt.eventually (h'.loc _ m.2)] with ζ u v
    refine ⟨fun w => funext (Fin.addCases (congrFun (u.1 (of_complex_lem_254 q w).1)) (congrFun (v.1 (of_complex_lem_254 q w).2))), fun y w => ?_⟩
    obtain ⟨y, y', rfl⟩ := aux_sym_1815 e y
    obtain ⟨u, u0, u1⟩ := u.2 _ (of_complex_lem_254 q w).1
    obtain ⟨v, v0, v1⟩ := v.2 _ (of_complex_lem_254 q w).2
    refine ⟨u * v, mul_ne_zero u0 v0, funext fun i => ?_⟩
    rw [aux_sym_2902.aux_sym_2838, aux_eq_lem_4363, aux_eq_lem_14707, u1, v1]
    exact mul_mul_mul_comm _ _ _ _
  · rintro _ ⟨p, m, p', m', rfl⟩
    obtain ⟨ζ, z, rfl⟩ := s m
    obtain ⟨ζ', z', rfl⟩ := s' m'
    have e1 : f (Fin.addCases ζ ζ') = ζ := funext fun j => by simp [f]
    have e2 : f' (Fin.addCases ζ ζ') = ζ' := funext fun j => by simp [f']
    exact ⟨Fin.addCases ζ ζ', ⟨e1.symm ▸ z, e2.symm ▸ z'⟩, by simp only [e1, e2]; exact aux_sym_9551 _ z _ z'⟩
end

def aux_sym_9729 (Θ : B.P r → α → ℂ) (β : Type) (δ : ℕ) (ε : ℝ) (𝔊 : Set (B.P r)) : Prop := ∃ C : ℝ, ∀ (N : ℕ) (F : Finset (B.P r))
  (l : B.P r → B.L r) (f : β → MvPolynomial α ℂ), 1 ≤ N → (∀ k, ∃ e ≤ δ, (f k).IsHomogeneous e) →
    (∀ p ∈ F, p ∈ 𝔊 ∧ aux_sym_7570 (l p) p ∧ aux_sym_1601 (l p) N ∧ ∀ k, eval (Θ p) (f k) = 0) → C * (N : ℝ) ^ ε < F.card →
    ∃ p ∈ F, ∃ p' ∈ F, p ∈ aux_sym_179 (l p') p' ∧ ∃ x : ℂ → B.P r, AuxNs4853 x ∧ x 0 = p ∧ (∀ t ∈ ball (0 : ℂ) 1, ∀ k, eval (Θ (x t)) (f k) = 0) ∧
      ∀ k, aux_sym_5787 k p → (∀ t ∈ ball (0 : ℂ) 1, x t ∈ aux_sym_179 k p) → mvpolyComplexDistDef_12 (1 + aux_sym_5355 (k ⊓ l p') p) fun t => aux_decl_368 (x t)
variable {Θ : B.P r → α → ℂ} {δ : ℕ} {ε c : ℝ}
theorem aux_sym_9729.AuxNs334 {n : Type} [Finite n] {𝔊 : n → Set (B.P r)} (h : ∀ i, aux_sym_9729 Θ β δ ε (𝔊 i)) {h_step_50903 : Set (B.P r)}
    (hc : ∀ p ∈ h_step_50903, ∃ i, p ∈ 𝔊 i) : aux_sym_9729 Θ β δ ε h_step_50903 := by
  have := Fintype.ofFinite n
  choose C hC using h
  refine ⟨∑ i, C i, fun N F l f n1 hf hF hc' => ?_⟩
  obtain ⟨i, F', u, v, w⟩ := aux_sym_2832.N.aux_sym_6291 C (fun i p => p ∈ 𝔊 i) (fun p m => hc p (hF p m).1) hc'
  obtain ⟨p, m, p', m', k⟩ := hC i N F' l f n1 hf (fun p m => ⟨v p m, (hF p (u m)).2⟩) w
  exact ⟨p, u m, p', u m', k⟩
def aux_sym_6687 (PP : Finset (aux_sym_5527 B.D.n)) (c : ℝ) (p : B.P r) : Prop := aux_sym_2832.auxDef_12497 c p.1 ∧ ∃ P ∈ PP, B.D.aux_sym_22 P c p.2
variable {B₂ : AuxNs6218 (g + g)} (e : Fin B.D.n ⊕ Fin B.D.n ≃ Fin B₂.D.n)
def aux_sym_4775 (s p : B.P r) : B₂.P (r + r) := (aux_sym_2836 s.1 p.1, aux_sym_2902.aux_sym_297 e s.2 p.2)
variable {e} [Fintype α] [Fintype β] (a : AuxStruct182) (b : AuxStruct44) (l1 : finrankDef_40) (aux_sym_1247 : convexMvpolyDetDef) (hc : 0 < c) (hε : 0 < ε)
include hc hε
theorem aux_sym_10390 (aux_sym_1306 : auxDef_11374) (cn : mvpolyComplexDistDef_6) {θ : aux_sym_3583 B.D.n ℝ → α → ℂ} {𝒯} (hM : 0 < M) (h3 : 3 ∣ M) (hθ : B.D.Base M θ 𝒯) (PP) :
    aux_sym_9729 (r := r) (aux_sym_2838 (aux_sym_2832.co M) θ) β δ ε {p | aux_sym_6687 PP c p} := by
  choose c' F u v w using fun P => aux_sym_1306 g r B P c hc
  have := fun P => (v P).to_subtype
  exact aux_sym_9729.AuxNs334 (fun i : Σ P : PP, F P => show aux_sym_9729 _ _ _ _ {p | aux_sym_22 i.2.1.1 i.2.1.2 (c' i.1) p} from
    cn g r B M δ α β θ 𝒯 _ _ _ ε hM h3 hθ (u _) hε) fun p ⟨m, P, k, m'⟩ => let ⟨q, s, t⟩ := w P p m m'; ⟨⟨⟨P, k⟩, q, s⟩, t⟩
include a b l1 aux_sym_1247
theorem aux_sym_5097 {𝔊} (h : aux_sym_1681 Θ 𝔊) (P : aux_sym_5527 B.E.n) : aux_sym_9729 Θ β δ ε {p ∈ 𝔊 | aux_sym_2832.auxDef_12497 c p.1 ∧ B.E.aux_sym_22 P c (B.aux_decl_311 p)} := by
  obtain ⟨C₁, e, c1, hd⟩ := aux_le_lem_9379 (r := r) a b P hc
  obtain ⟨m, hm⟩ : ∃ m, ∀ U (T : aux_sym_9078.aux_sym_3628 (g + r)), aux_sym_2832.aux_sym_5170 U T < m ∧ aux_sym_2832.aux_sym_10299 U T < m := ⟨_ + _ + 1, fun U T =>
    ⟨Nat.lt_succ_of_le ((Submodule.finrank_le _).trans le_self_add), Nat.lt_succ_of_le ((Submodule.finrank_le _).trans le_add_self)⟩⟩
  obtain ⟨C, hC⟩ := AuxNs5826.AuxNs334 (fun i : Fin m × Fin m => aux_sym_4293 (β := β) (δ := δ) a b h
    hc (show 0 < ε / (e + 2 : ℕ) by positivity) (i.1, i.2)) (h_step_50903 := {q | q.1 ∈ 𝔊}) fun q h => ⟨(⟨_, (hm _ _).1⟩, ⟨_, (hm _ _).2⟩), h, rfl⟩
  refine ⟨C * C₁ ^ (ε / (e + 2 : ℕ)), fun N F l f n1 hf hF hcard => ?_⟩
  obtain ⟨_, hp, p', hp', Y, v, q, x, d, r1, r2, aux_sym_1252, rfl, aux_sym_8663, aux_sym_1726, aux_sym_9842, aux_sym_6830⟩ := hC ⟨f, hf⟩ (C₁ * N ^ (e + 2)) F l
    (one_le_mul_of_one_le_of_one_le c1 (one_le_pow₀ (Nat.one_le_cast.2 n1))) (fun p m =>
      let ⟨u1, aux_sym_8753, aux_sym_10939, u4⟩ := hF p m
      ⟨u1.1, u4, u1.2.1, aux_sym_8753, hd N _ p n1 u1.2.1 u1.2.2 aux_sym_8753 aux_sym_10939⟩) (by
      rwa [Real.mul_rpow (by linarith) (by positivity), ← Real.rpow_natCast N, ← Real.rpow_mul N.cast_nonneg,
        mul_div_cancel₀ _ (by positivity), ← mul_assoc])
  obtain ⟨t1, t2⟩ := complex_dist_mem_lem_11 a b l1 aux_sym_1247 r1 r2 aux_sym_1252 aux_sym_8663 aux_sym_1726 aux_sym_9842 fun t m => (aux_sym_6830 t m).2
  exact ⟨_, hp, p', hp', ((((l1 g r B).2 _ _).1 (hF p' hp').2.1).2 _).2 (((((l1 g r B).2 _ _).1 r2).2 _).1 t1), x, aux_sym_1252, rfl,
    fun t m => (aux_sym_6830 t m).1, t2⟩
theorem aux_sym_6121 (aux_sym_1306 : auxDef_11374) (aux_sym_976 : auxDef_5763) (q : aux_sym_2902.auxDef_688 e) {θ : aux_sym_3583 B.D.n ℝ → α → ℂ} {𝒯} (hM : 0 < M) (h3 : 3 ∣ M) (hθ : B.D.Base M θ 𝒯) (PP) :
    aux_sym_9729 (aux_sym_2838 (auxDef_12874 (aux_sym_2832.co M)) (aux_sym_2902.aux_sym_2838 e θ θ)) β δ ε {z | ∃ s p : B.P r, aux_sym_6687 PP c s ∧ aux_sym_6687 PP c p ∧ z = aux_sym_4775 e s p} := by
  obtain ⟨n, _, 𝔊, g1, g2⟩ := aux_decl_61 (g := g) (r := r) a.G.aux_sym_7565 a.G.aux_sym_5950 hM hc
  choose n' i' h_step_50903 aux_sym_8244 aux_sym_10718 using aux_mem_lem_2485 b.aut b.aux_sym_1032 hM b.slice b.aux_sym_2926 b.aux_sym_5452 h3 hθ
  choose 𝒞 s1 s2 using fun P => b.aux_sym_807 B.D P c hc
  choose Q c' aux_sym_1323 aux_sym_1492 using fun P P' => aux_sym_976 _ _ _ e q P P' c hc
  choose c₂ F u v w using fun P P' => aux_sym_1306 _ (r + r) B₂ (Q P P') _ (lt_min hc (aux_sym_1323 P P'))
  have := fun P => (s1 P).to_subtype
  have := fun P P' => (v P P').to_subtype
  refine aux_sym_9729.AuxNs334 (fun i : (n × n) × Σ P : PP × PP, ((Σ a : 𝒞 P.1, n' a) × Σ a : 𝒞 P.2, n' a) × F P.1 P.2 =>
    aux_sym_5097 a b l1 aux_sym_1247 (u i.2.1.1 i.2.1.2) hε (aux_decl_351 b.aut b.aux_sym_1032 (eq_of_complex_lem_1021 (g1 i.1.1) (g1 i.1.2))
      (eq_of_complex_lem_513 q b.aut (aux_sym_8244 _ i.2.2.1.1.2) (aux_sym_8244 _ i.2.2.1.2.2)) hc) i.2.2.2.1.1) ?_
  rintro _ ⟨s, p, ⟨m, P, k, t⟩, ⟨m', P', k', t'⟩, rfl⟩
  obtain ⟨⟨i, u1⟩, i₂, aux_sym_8753⟩ := And.intro (g2 _ m) (g2 _ m')
  obtain ⟨⟨d, aux_sym_10939, u4⟩, d', h_step_45198, h_step_16111⟩ := And.intro (s2 P _ t) (s2 P' _ t')
  obtain ⟨⟨j, h_step_49931⟩, j', h_step_19994⟩ := And.intro (aux_sym_10718 d _ u4) (aux_sym_10718 d' _ h_step_16111)
  have m₂ := ((a.l.fld_172 g r g r).1 _ _).2.1 c m m'
  obtain ⟨y, χ, y'⟩ := aux_sym_1492 P P' _ _ t t'
  have c0 := lt_min hc (aux_sym_1323 P P')
  obtain ⟨o, aux_sym_9003, aux_sym_6212⟩ := w P P' (aux_sym_4775 e s p) ⟨m₂.1, (a.G.f.fld_268 _).2.1 _ _ _ c0 (min_le_left _ _) m₂.2.1, m₂.2.2⟩
    ⟨y, χ, (a.G.f.fld_92 _ Unit _ _ χ (aux_sym_1323 P P') y').1 _ c0 (min_le_right _ _)⟩
  exact ⟨((i, i₂), ⟨(⟨P, k⟩, ⟨P', k'⟩), (⟨⟨d, aux_sym_10939⟩, j⟩, ⟨⟨d', h_step_45198⟩, j'⟩), ⟨o, aux_sym_9003⟩⟩), ⟨⟨_, u1, _, aux_sym_8753, rfl⟩, ⟨_, h_step_49931, _, h_step_19994, rfl⟩, m₂⟩, aux_sym_6212.1, aux_sym_6212.2.2⟩
end AuxNs1671.J

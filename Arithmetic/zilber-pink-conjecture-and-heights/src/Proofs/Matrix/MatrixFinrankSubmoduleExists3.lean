import Proofs.Matrix.MatrixSubmoduleLinearMap81

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2639.R
open Matrix Complex Module aux_sym_6671.L aux_sym_6671.aux_sym_2902 aux_sym_6671.E aux_sym_6671.LT aux_sym_6671.E.AuxNs2752
open LieAlgebra (IsSimple)
open aux_sym_10278 (aux_sym_9701)
open Submodule (map comap)

section
variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤] [IsSimple ℂ 𝔤] {H : LieSubalgebra ℂ 𝔤}
theorem aux_lem_26476 (_ : H.IsCartanSubalgebra) : ∃ r, Nonempty (LieAlgebra.Basis (Fin r) H) := by
  classical
  have : IsAddTorsionFree 𝔤 := .of_isTorsionFree ℂ 𝔤
  obtain ⟨ι, _, ⟨b⟩⟩ : ∃ (ι : Type) (_ : Fintype ι), Nonempty (LieAlgebra.Basis ι H) := ⟨_, inferInstance,
    (LieAlgebra.exists_basis_of_base (LieAlgebra.IsKilling.rootSystem H).nonempty_base.some).nonempty⟩
  have g := (Fintype.equivFin ι).symm
  exact ⟨_, ⟨⟨b.A.submatrix g g, b.h ∘ g, b.e ∘ g, b.f ∘ g, by rw [g.surjective.range_comp]; exact b.5, by
    rw [g.surjective.range_comp, g.surjective.range_comp]; exact b.6, b.7.comp g g.injective, nondegenerate_of_det_ne_zero (by
      rw [det_submatrix_equiv_self]; exact b.8.det_ne_zero), fun _ => b.9 _, fun _ _ => b.10 _ _, fun _ _ => b.11 _ _,
    fun _ _ => b.12 _ _, fun _ _ d => b.13 _ _ (g.injective.ne d)⟩⟩⟩
theorem aux_decl_33 (a : ∀ x ∈ H, ∀ y ∈ H, ⁅x, y⁆ = 0) (a' : ∀ y, (∀ x ∈ H, ⁅x, ⁅x, y⁆⁆ = 0) → y ∈ H) :
    ∃ r, Nonempty (LieAlgebra.Basis (Fin r) H) :=
  have : IsLieAbelian H := ⟨fun x y => Subtype.ext (a _ x.2 _ y.2)⟩
  aux_lem_26476 ⟨inferInstance, le_antisymm (fun y m => a' y fun x k =>
    a x k _ ((LieSubalgebra.mem_normalizer_iff' H y).1 m x k)) H.le_normalizer⟩
theorem aux_lem_356 {r : ℕ} (b : LieAlgebra.Basis (Fin r) H) (s : b.A.IsSymm) {x y : 𝔤} (h : ∀ t : H, (∃ z : ℂ, ⁅t.1, x⁆ = z • x) ∧
    ∃ z : ℂ, ⁅t.1, y⁆ = z • y) (u : x ∉ H) (v : ⁅x, y⁆ ∉ H) : ⁅x, ⁅x, y⁆⁆ = 0 := by_contra fun d => by
  obtain ⟨J, _, B, w, W⟩ := complex_exists_lem_5 b
  obtain ⟨N, aux_sym_6129⟩ := aux_exists_lem_230 (aux_sym_3842 b) s
  let P := fun (y : 𝔤) (v : Fin r → ℤ) => ∀ t : H, ⁅t.1, y⁆ = (∑ k, v k * b.baseSupp k t) • y
  have ex : ∀ y ≠ 0, ∃ j, B.repr y j ≠ 0 := fun y n => Finsupp.ne_iff.1 ((map_ne_zero_iff _ B.repr.injective).2 n)
  have p0 : ∀ y ≠ 0, (∀ t : H, ∃ z : ℂ, ⁅t.1, y⁆ = z • y) → ∃ v, P y v := fun y n k => (ex y n).elim fun j m =>
    ⟨w j, fun t => (k t).elim fun z e => W.aux_decl_213 e m ▸ e⟩
  have p1 : ∀ {y y' v v'}, P y v → P y' v' → P ⁅y, y'⁆ (v + v') := fun a a' t => by
    simp only [leibniz_lie t.1, a t, a' t, smul_lie, lie_smul, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib, add_smul]
  have p2 : ∀ {y v}, P y v → y ≠ 0 → v ⬝ᵥ b.A *ᵥ v ≤ 2 ∧ (y ∉ H → v ⬝ᵥ b.A *ᵥ v = 2) := fun {y v} a n => by
    obtain ⟨j, m⟩ := ex y n
    by_cases z : v = 0
    · exact ⟨by simp [z], fun k => absurd (aux_lem_40 (W := H.toSubmodule) B fun j m => W.tor j ((W.wt a m).trans z)) k⟩
    · exact have := aux_sym_6129.aux_eq_lem_10346 (W.wt a m ▸ W.aux_sym_638 j (W.wt a m ▸ z) :); ⟨this.le, fun _ => this⟩
  have n1 : x ≠ 0 := fun e => u (e ▸ zero_mem H)
  have aux_sym_6544 : y ≠ 0 := fun e => d (by simp [e])
  obtain ⟨p, a⟩ := p0 x n1 fun t => (h t).1
  obtain ⟨q, a'⟩ := p0 y aux_sym_6544 fun t => (h t).2
  have aux_sym_1323 := (p2 a n1).2 u
  have aux_sym_1492 := (p2 a' aux_sym_6544).1
  have aux_sym_4257 := (p2 (p1 a a') fun e => v (e ▸ zero_mem H)).2 v
  have aux_sym_9620 := (p2 (p1 a (p1 a a')) d).1
  simp only [mulVec_add, add_dotProduct, dotProduct_add] at aux_sym_4257 aux_sym_9620
  omega
end

variable {n : ℕ} {L : MatrixSumStruct n} {S T T₀ : Submodule ℂ (aux_sym_3583 n ℂ)} {e ε : aux_sym_5046 n ℂ}
theorem aux_sym_5784.top (s : aux_sym_5784 L S) : aux_sym_5784 L ⊤ := ⟨fun _ _ _ _ => trivial, fun x k a _ => by
  rw [aux_decl_12, trace_eq_lem_82, show ad L ℂ x = 0 from ext_iff_mulVec.2 fun b => by
    rw [aux_eq_lem_10312, show _ *ᵥ x = 0 from k b trivial, neg_zero, zero_mulVec], zero_mul, trace_zero],
  s.inv.imp fun _ h => ⟨h.1, fun _ _ => trivial, h.2.2⟩⟩
theorem aux_sym_6941.aux_decl_27 (h : aux_sym_6941 L S e) (s : aux_sym_5784 L S) : ∃ (𝔤 : Type) (_ : LieRing 𝔤) (_ : LieAlgebra ℂ 𝔤) (_ : FiniteDimensional ℂ 𝔤)
    (_ : IsSimple ℂ 𝔤) (j : 𝔤 →ₗ[ℂ] aux_sym_3583 n ℂ) (p : aux_sym_3583 n ℂ →ₗ[ℂ] 𝔤), (∀ x, p (j x) = x) ∧ (∀ a, j (p a) = e *ᵥ a) ∧
      ∀ x y, j ⁅x, y⁆ = aux_sym_1028 L (j x) (j y) := by
  letI := aux_sym_8942 L ℂ
  letI := la L ℂ
  let K : LieSubalgebra ℂ (aux_sym_3583 n ℂ) := { LinearMap.eqLocus e.mulVecLin LinearMap.id with
    lie_mem' := fun {a b} (u : e *ᵥ a = a) v => h.aux_sym_407 a (u ▸ h.le a) b v }
  obtain ⟨x, x1, aux_sym_9368⟩ := h.ex
  refine ⟨K, _, _, inferInstance, ⟨fun I => or_iff_not_imp_left.2 fun d => eq_top_iff.2 fun b _ => ?_, fun a => aux_sym_9368 (h.aux_eq_zero_lem_871 s x1
    fun b u => congrArg Subtype.val (a.trivial ⟨b, u⟩ ⟨x, x1⟩))⟩, K.incl.toLinearMap, e.mulVecLin.codRestrict K.toSubmodule h.aux_sym_2758,
    fun x => Subtype.ext x.2, fun _ => rfl, fun _ _ => rfl⟩
  obtain ⟨z, aux_sym_7014, aux_sym_619⟩ := (Submodule.ne_bot_iff I.toSubmodule).1 (mt (LieSubmodule.toSubmodule_eq_bot I).1 d)
  obtain ⟨c, c1, c2⟩ := h.min (I.toSubmodule.map K.incl.toLinearMap) (fun a u _ ⟨c, v, w⟩ t => ⟨⁅(⟨_, h.aux_sym_2758 a⟩ : K), c⁆,
    I.lie_mem v, (congrArg (aux_sym_1028 L _) w).trans (h.aux_sym_47 s (s.sub a u) t).symm⟩) z ⟨z, aux_sym_7014, rfl⟩ z.2 (fun d => aux_sym_619 (Subtype.ext d)) b
  exact (Subtype.ext (c2.trans b.2) : c = b) ▸ c1
variable (L S T) in
def aux_sym_9729 : Prop := (∀ t ∈ T, (∀ b ∈ S, aux_sym_1028 L t b ∈ S) ∧ ∀ t' ∈ T, aux_sym_1028 L t t' = 0) ∧ ∀ z ∈ S, (∀ t ∈ T, aux_sym_1028 L t (aux_sym_1028 L t z) = 0) → z ∈ T
theorem aux_sym_6941.tor (h : aux_sym_6941 L S e) (s : aux_sym_5784 L S) (c : aux_sym_9729 L S T) : ∀ t ∈ T, e *ᵥ t ∈ T := fun t u => c.2 _ (h.le t) fun a v => by
  rw [← h.aux_lem_290 s (c.1 a v).1, (c.1 a v).2 t u, mulVec_zero, aux_sym_1028, mulVec_zero]
theorem aux_sym_6941.aux_decl_33 (h : aux_sym_6941 L S e) (s : aux_sym_5784 L S) (c : aux_sym_9729 L S T) : ∃ (𝔤 : Type) (_ : LieRing 𝔤) (_ : LieAlgebra ℂ 𝔤)
    (_ : FiniteDimensional ℂ 𝔤) (_ : IsSimple ℂ 𝔤) (j : 𝔤 →ₗ[ℂ] aux_sym_3583 n ℂ) (p : aux_sym_3583 n ℂ →ₗ[ℂ] 𝔤) (H : LieSubalgebra ℂ 𝔤) (r : ℕ)
    (_ : LieAlgebra.Basis (Fin r) H), (∀ x, p (j x) = x) ∧ (∀ a, j (p a) = e *ᵥ a) ∧ (∀ x, e *ᵥ j x = j x) ∧
      (∀ x, x ∈ H ↔ j x ∈ T) ∧ ∀ a, (∀ b ∈ S, aux_sym_1028 L a b ∈ S) → ∀ y, j ⁅p a, y⁆ = aux_sym_1028 L a (j y) := by
  obtain ⟨𝔤, _, _, _, _, j, p, aux_sym_7167, aux_sym_4350, aux_sym_725⟩ := h.aux_decl_27 s
  have aux_sym_5151 : ∀ x, e *ᵥ j x = j x := fun x => by rw [← aux_sym_4350, aux_sym_7167]
  have h_step_51152 : ∀ a, (∀ b ∈ S, aux_sym_1028 L a b ∈ S) → ∀ y, j ⁅p a, y⁆ = aux_sym_1028 L a (j y) := fun a u y => by rw [aux_sym_725, aux_sym_4350, ← h.aux_sym_47 s u (aux_sym_5151 y)]
  have h_step_48002 : ∀ x y, j x ∈ T → j y ∈ T → ⁅x, y⁆ = 0 := fun x y u v => by rw [← aux_sym_7167 ⁅x, y⁆, aux_sym_725, (c.1 _ u).2 _ v, map_zero]
  obtain ⟨r, ⟨b⟩⟩ := R.aux_decl_33 (H := ⟨T.comap j, fun u v => Set.mem_of_eq_of_mem (h_step_48002 _ _ u v) (zero_mem (T.comap j))⟩)
    (fun x u y v => h_step_48002 x y u v) fun y k => c.2 _ (aux_sym_5151 y ▸ h.le _) fun t u => by
      rw [← h_step_51152 t (c.1 t u).1, ← h_step_51152 t (c.1 t u).1, k _ (show j (p t) ∈ T from aux_sym_4350 t ▸ h.tor s c t u), map_zero]
  exact ⟨𝔤, _, _, ‹_›, ‹_›, j, p, _, r, b, aux_sym_7167, aux_sym_4350, aux_sym_5151, fun _ => Iff.rfl, h_step_51152⟩
variable (L) in
abbrev aux_sym_8790 (a : aux_sym_3583 n ℂ) (z : ℂ) := Module.End.eigenspace (ad L ℂ a).mulVecLin z
variable (L e) in
abbrev aux_decl_458 := ⨅ a ∈ LinearMap.range e.mulVecLin, LinearMap.ker (ad L ℂ a).mulVecLin
theorem iff_of_complex_lem_49 {a y : aux_sym_3583 n ℂ} {z : ℂ} : y ∈ aux_sym_8790 L a z ↔ aux_sym_1028 L a y = z • y := Module.End.mem_eigenspace_iff

theorem finrank_linear_map_eq_zero_of_matrix_lem (ty : auxDef_7525) (aux_sym_5355 : Lie.auxDef_229) (s : aux_sym_5784 L S) (h : aux_sym_6941 L S e) (h₀ : aux_sym_6941 L ⊤ ε) (aux_sym_2758 : ε * e = e) (c : aux_sym_9729 L ⊤ T) (c₀ : aux_sym_9729 L S T₀)
    (l : T₀ ≤ T) {m : (ℂ ≃+* ℂ) → aux_sym_3583 n ℂ} (m1 : ∀ σ, m σ ∈ T₀ ∧ ∀ y, aux_sym_1028 L (m σ) (aux_sym_1028 L (m σ) (aux_sym_1028 L (m σ) y)) = aux_sym_1028 L (m σ) y)
    (aux_sym_2268 : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (R : aux_sym_3583 n ℂ →ₗ[ℂ] Matrix ι ι ℂ), (∀ a, R (e *ᵥ a) = R a) →
      (∀ a, (∀ b ∈ S, aux_sym_1028 L a b ∈ S) → ∀ b, R (aux_sym_1028 L a b) = R a * R b - R b * R a) →
      (∀ σ, ∃ X, X * X = -1 ∧ ∀ b, X * R b - R b * X = (2 * I) • R (aux_sym_1028 L (m σ) b)) → R = 0) :
    (∀ y, (∀ t ∈ T₀, e *ᵥ t = t → aux_sym_1028 L t y = 0) → y ∈ LinearMap.range e.mulVecLin ⊔ aux_decl_458 L e) ∧
    4 ≤ finrank ℂ ↥(LinearMap.range e.mulVecLin ⊓ T₀) ∧ ∃ σ ν, (∀ a b c, ε *ᵥ a = a → (∀ s ∈ T, (∃ z, a ∈ aux_sym_8790 L s z) ∧
      ∃ z, b ∈ aux_sym_8790 L s z) → a ∉ T → c = aux_sym_1028 L a b → c ∉ T → aux_sym_1028 L a c = 0) ∧ ν ∈ T ∧ ε *ᵥ ν = ν ∧ ⨆ i : ℤ, aux_sym_8790 L ν i = ⊤ ∧
      finrank ℂ ↥(aux_decl_458 L e ⊓ aux_sym_8790 L (ε *ᵥ m σ) 1) < finrank ℂ ↥(LinearMap.range e.mulVecLin ⊓ aux_sym_8790 L (ε *ᵥ m σ) 1) ∧
      ((ε *ᵥ m σ ∈ LinearMap.range e.mulVecLin ∧ ⨆ i : ℤ, aux_sym_8790 L ν (2 * i) = LinearMap.range e.mulVecLin ⊔ aux_decl_458 L e) ∨
        ((aux_sym_8790 L ν 0).map ε.mulVecLin = LinearMap.range e.mulVecLin ⊔ T.map ε.mulVecLin ∧ finrank ℂ (T.map ε.mulVecLin) ≤ 7)) := by
  obtain ⟨𝔤, _, _, _, _, j, p, H, r, b, aux_sym_7167, aux_sym_4350, aux_sym_725, aux_sym_5151, h_step_51152⟩ := h₀.aux_decl_33 s.top c
  obtain ⟨𝔰, _, _, _, _, i, q, H', r', b', aux_sym_7635, aux_sym_4725, aux_sym_5959, aux_sym_6145, aux_sym_8537⟩ := h.aux_decl_33 s c₀
  replace h_step_51152 := fun a => h_step_51152 a fun _ _ => trivial
  have aux_sym_9285 : Function.Injective j := Function.LeftInverse.injective aux_sym_7167
  have ii : Function.Injective i := Function.LeftInverse.injective aux_sym_7635
  have h_step_48002 : ∀ x y, aux_sym_1028 L (j x) y = j ⁅x, p y⁆ := fun x y => by rw [← lie_skew, map_neg, h_step_51152, aux_sym_1028, aux_eq_lem_10312]
  have aux_sym_9517 : ∀ a, (∀ b ∈ S, aux_sym_1028 L a b ∈ S) → ∀ y, q (aux_sym_1028 L a y) = ⁅q a, q y⁆ := fun a u y => ii (by rw [aux_sym_8537 a u, aux_sym_4725, aux_sym_4725, h.aux_lem_290 s u])
  have aux_sym_1305 : ∀ z, j (p (i z)) = i z := fun z => by rw [aux_sym_4350, ← aux_sym_5959, mulVec_mulVec, aux_sym_2758]
  obtain ⟨f, f1⟩ : ∃ f : 𝔰 →ₗ⁅ℂ⁆ 𝔤, ∀ z, j (f z) = i z := ⟨⟨p.comp i, fun {x y} => aux_sym_9285 (show j (p (i _)) = j ⁅p (i x), p (i y)⁆ by
    rw [aux_sym_1305, h_step_51152, aux_sym_1305, ← aux_sym_8537 _ (s.sub _ (aux_sym_5959 x ▸ h.le _)), aux_sym_7635])⟩, aux_sym_1305⟩
  have aux_sym_4494 : Function.Injective f := fun x y u => ii (by rw [← f1, u, f1])
  have ac : ∀ σ, aux_sym_8442 f (p (m σ)) (⟨q (m σ), (aux_sym_6145 _).2 (aux_sym_4725 _ ▸ h.tor s c₀ _ (m1 σ).1)⟩ : H') := fun σ y =>
    aux_sym_9285 (by rw [h_step_51152, f1, f1, aux_sym_8537 _ (c₀.1 _ (m1 σ).1).1])
  have aux_sym_1945 : ∀ σ, LieAlgebra.ad ℂ 𝔤 (p (m σ)) ^ 3 = LieAlgebra.ad ℂ 𝔤 (p (m σ)) := fun σ => LinearMap.ext fun y =>
    aux_sym_9285 (show j ⁅_, ⁅_, ⁅_, y⁆⁆⁆ = j ⁅_, y⁆ by simp only [h_step_51152, (m1 σ).2])
  have aux_sym_5336 : aux_decl_458 L e = (aux_decl_497 f).comap p := Submodule.ext fun y => by
    simp only [aux_decl_497, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.mem_ker, LieAlgebra.ad_apply, ← map_eq_zero_iff j aux_sym_9285,
      ← h_step_48002, f1]
    exact ⟨fun k z => k _ ⟨_, aux_sym_5959 z⟩, fun k _ ⟨a, u⟩ => ((aux_sym_4725 a).trans u) ▸ k (q a)⟩
  have aux_sym_5555 : LinearMap.range e.mulVecLin = f.range.toSubmodule.map j := le_antisymm (fun _ ⟨a, u⟩ =>
    ⟨_, ⟨q a, rfl⟩, (f1 _).trans ((aux_sym_4725 a).trans u)⟩) fun _ ⟨_, ⟨z, u⟩, v⟩ => ⟨i z, (aux_sym_5959 z).trans ((f1 z).symm.trans ((congrArg j u).trans v))⟩
  have aux_sym_3657 : ∀ A B : Submodule ℂ 𝔤, A.map j ⊔ B.comap p = (A ⊔ B).comap p := fun A B => le_antisymm (sup_le (fun _ ⟨a, u, v⟩ =>
    v ▸ Submodule.mem_comap.2 ((aux_sym_7167 a).symm ▸ Submodule.mem_sup_left u)) (Submodule.comap_mono le_sup_right)) fun y u => by
      obtain ⟨a, v, d, w, t⟩ := Submodule.mem_sup.1 (Submodule.mem_comap.1 u)
      exact Submodule.mem_sup.2 ⟨_, ⟨a, v, rfl⟩, y - j a, Submodule.mem_comap.2 (by
        rwa [map_sub, aux_sym_7167, ← t, add_sub_cancel_left]), add_sub_cancel _ _⟩
  have aux_sym_9236 : ∀ x z, (Module.End.eigenspace (LieAlgebra.ad ℂ 𝔤 x) z).map j ≤ aux_sym_8790 L (j x) z ∧
      aux_sym_8790 L (j x) z ≤ (Module.End.eigenspace (LieAlgebra.ad ℂ 𝔤 x) z).comap p := fun x z =>
    ⟨fun _ ⟨y, u, v⟩ => v ▸ iff_of_complex_lem_49.2 (by rw [h_step_48002, aux_sym_7167, ← map_smul]; exact congrArg j (Module.End.mem_eigenspace_iff.1 u)),
      fun y u => Module.End.mem_eigenspace_iff.2 (by rw [← map_smul, ← iff_of_complex_lem_49.1 u, h_step_48002, aux_sym_7167]; rfl)⟩
  have aux_sym_4183 : ∀ x, ⨆ k : ℤ, aux_sym_8790 L (j x) k = (Lie.aux_sym_35 x).comap p := fun x => le_antisymm
    (iSup_le fun k => (aux_sym_9236 x k).2.trans (Submodule.comap_mono (le_iSup (fun k : ℤ => Module.End.eigenspace _ (k : ℂ)) k))) (by
      rw [← sup_bot_eq (Lie.aux_sym_35 x), ← aux_sym_3657, Lie.aux_sym_35, Submodule.map_iSup]
      exact sup_le (iSup_mono fun k => (aux_sym_9236 x k).1) (le_iSup_of_le 0 fun y (u : p y = 0) => iff_of_complex_lem_49.2 (by simp [h_step_48002, u])))
  have aux_sym_7150 : ∀ x, aux_sym_8790 L (j x) 1 = (Module.End.eigenspace (LieAlgebra.ad ℂ 𝔤 x) 1).map j := fun x => le_antisymm (fun y u =>
    ⟨_, (aux_sym_9236 x 1).2 u, by rw [← one_smul ℂ y, ← iff_of_complex_lem_49.1 u, h_step_48002, aux_sym_7167]⟩) (aux_sym_9236 x 1).1
  have aux_sym_9378 : ∀ A B : Submodule ℂ 𝔤, A.comap p ⊓ B.map j = (A ⊓ B).map j := fun A B => Submodule.ext fun y =>
    ⟨fun ⟨u, z, v, w⟩ => ⟨z, ⟨aux_sym_7167 z ▸ w ▸ Submodule.mem_comap.1 u, v⟩, w⟩, fun ⟨z, v, w⟩ =>
      ⟨w ▸ Submodule.mem_comap.2 ((aux_sym_7167 z).symm ▸ v.1), z, v.2, w⟩⟩
  have aux_sym_7587 : ∀ A : Submodule ℂ 𝔤, finrank ℂ (A.map j) = finrank ℂ A := fun A => (Submodule.equivMapOfInjective j aux_sym_9285 A).finrank_eq.symm
  have aux_sym_1301 : T.map ε.mulVecLin = H.toSubmodule.map j := le_antisymm (fun _ ⟨t, u, v⟩ => ⟨p t, (aux_sym_5151 _).2 (aux_sym_4350 t ▸ h₀.tor s.top c t u),
    (aux_sym_4350 t).trans v⟩) fun _ ⟨x, u, v⟩ => ⟨j x, (aux_sym_5151 x).1 u, (aux_sym_725 x).trans v⟩
  have n1 : ∃ x ∈ Set.range fun σ => p (m σ), x ∉ aux_decl_497 f := by
    by_contra! k
    obtain ⟨x, x1, aux_sym_9368⟩ := h.ex
    have := LinearMap.congr_fun (aux_sym_2268 _ ((aux_sym_5248 L ℂ).comp e.mulVecLin) (fun a => congrArg (ad L ℂ) (h.aux_sym_2758 a)) (fun a u y =>
      (congrArg (ad L ℂ) (h.hom s u y)).trans (aux_eq_lem_5927 _ _)) fun σ => ⟨I • 1, by simp [smul_smul], fun y => by
        rw [LinearMap.comp_apply _ _ (aux_sym_1028 L _ _), mulVecLin_apply, h.aux_lem_290 s (c₀.1 _ (m1 σ).1).1, ← aux_sym_4725, ← f1, ← h_step_51152,
          LT.aux_iff_lem_1823.1 (k _ ⟨σ, rfl⟩)]
        simp⟩) x
    exact aux_sym_9368 (h.aux_eq_zero_lem_871 s x1 fun y _ => by rw [aux_sym_1028, aux_eq_lem_10312, ← x1, show ad L ℂ (e *ᵥ x) = 0 from this, zero_mulVec, neg_zero])
  have aux_sym_6544 : ¬ Lie.Ab b'.A (aux_sym_5600 (fun i => f (b'.e i)) (Set.range fun σ => p (m σ))) := fun a => by
    obtain ⟨t, ρ, aux_sym_6612, r1, r2⟩ := matrix_linear_map_ne_zero_lem_2 aux_sym_5355 b' a
    refine aux_sym_6612 (LinearMap.ext fun z => aux_sym_7635 z ▸ LinearMap.congr_fun (aux_sym_2268 t (ρ.comp q) (fun a => congrArg ρ (by rw [← aux_sym_4725, aux_sym_7635]))
      (fun a u y => (congrArg ρ (aux_sym_9517 a u y)).trans (r1 _ _)) fun σ => ?_) (i z))
    obtain ⟨μ, v, -⟩ := (ac σ).min (b' := b') aux_sym_4494 (aux_sym_1945 σ)
    exact (r2 _ μ ⟨_, ⟨σ, rfl⟩, fun k => ((ac σ).aux_sym_2110 k).1.trans (by rw [v, Int.cast_smul_eq_zsmul])⟩ v).imp fun X k =>
      ⟨k.1, fun y => (k.2 _).trans (congrArg (fun z => (2 * I) • ρ z) (aux_sym_9517 _ (c₀.1 _ (m1 σ).1).1 y).symm)⟩
  obtain ⟨t1, t2, -, aux_sym_9222, _, ⟨σ, rfl⟩, ν, aux_sym_8421, aux_sym_9739, aux_sym_7625, aux_sym_1493⟩ := ty 𝔤 H r b 𝔰 H' r' b' f _
    (fun z => n1.elim fun x u => u.2 (LT.aux_iff_lem_1823.2 fun y => by simp [z]))
    (fun _ ⟨z, u, v⟩ => (aux_sym_5151 _).2 (((congrArg j v).symm.trans (f1 z)) ▸ l ((aux_sym_6145 z).1 u))) (Set.forall_mem_range.2 fun σ =>
      ⟨(aux_sym_5151 _).2 (aux_sym_4350 _ ▸ h₀.tor s.top c _ (l (m1 σ).1)), aux_sym_1945 σ, (LieSubalgebra.mem_normalizer_iff _ _).2 fun _ ⟨z, u⟩ =>
        ⟨_, (ac σ z).symm.trans (congrArg _ u)⟩⟩) n1 aux_sym_6544
  refine ⟨fun y k => ?_, t2.trans ((Submodule.equivMapOfInjective i ii H'.toSubmodule).finrank_eq.trans_le (Submodule.finrank_mono
    fun _ ⟨z, u, v⟩ => v ▸ ⟨⟨_, aux_sym_5959 z⟩, (aux_sym_6145 z).1 u⟩)), σ, j ν, fun a y d u v w e' w' => ?_, (aux_sym_5151 ν).1 aux_sym_8421, aux_sym_725 ν, ?_, ?_,
    aux_sym_1493.imp (fun t => ⟨aux_sym_5555.ge ⟨_, t.1, aux_sym_4350 _⟩, ?_⟩) fun t => ⟨?_, aux_sym_1301 ▸ (aux_sym_7587 _).trans_le t.2⟩⟩
  · rw [aux_sym_5336, aux_sym_5555, aux_sym_3657]
    exact aux_sym_9222 _ fun x u => aux_sym_9285 (by rw [← h_step_48002, f1, k _ ((aux_sym_6145 x).1 u) (aux_sym_5959 x), map_zero])
  · obtain ⟨a, rfl⟩ : ∃ x, j x = a := ⟨p a, (aux_sym_4350 a).trans u⟩
    rw [h_step_48002] at e'
    subst e'
    rw [h_step_48002, aux_sym_7167, aux_lem_356 b t1 (fun t => (v _ ((aux_sym_5151 _).1 t.2)).imp (Exists.imp fun z k => aux_sym_7167 a ▸ Module.End.mem_eigenspace_iff.1
      ((aux_sym_9236 _ z).2 k)) (Exists.imp fun z k => Module.End.mem_eigenspace_iff.1 ((aux_sym_9236 _ z).2 k))) (mt (aux_sym_5151 _).1 w) (mt (aux_sym_5151 _).1 w'),
      map_zero]
  · rw [aux_sym_4183, aux_sym_9739, Submodule.comap_top]
  · rwa [← aux_sym_4350, aux_sym_7150, aux_sym_5336, aux_sym_5555, aux_sym_9378, ← Submodule.map_inf _ aux_sym_9285, aux_sym_7587, aux_sym_7587]
  · rw [aux_sym_5336, aux_sym_5555, aux_sym_3657, ← t.2, ← aux_sym_4183]
    refine iSup_congr fun k => Submodule.ext fun y => ?_
    rw [iff_of_complex_lem_49, iff_of_complex_lem_49, map_smul, aux_sym_1028, aux_sym_1028, aux_sym_8511, smul_mulVec, inv_smul_eq_iff₀ two_ne_zero, smul_smul]
  · rw [aux_sym_5555, aux_sym_1301, ← Submodule.map_sup, ← t.1, ← Module.End.eigenspace_zero]
    exact le_antisymm (fun _ ⟨y, u, v⟩ => ⟨_, (aux_sym_9236 ν 0).2 u, (aux_sym_4350 y).trans v⟩) fun _ ⟨y, u, v⟩ =>
      ⟨_, (aux_sym_9236 ν 0).1 ⟨y, u, rfl⟩, (aux_sym_725 y).trans v⟩

end aux_sym_6671.aux_sym_2639.R

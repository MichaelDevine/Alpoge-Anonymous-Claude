import Proofs.NumberField.NumberFieldPlaceMvpoly91
import Proofs.WittVector.WittMvpolySubmoduleEq6

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.Flat
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial
open aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs2270 (aux_decl_674 aux_lem_6972 witt_alg_hom_lem aux_mem_lem_1915)

namespace AuxNs6042

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {ι ι' κ κ' : Type} {K : Type} [Field K]

abbrev aux_decl_902 (n : ℕ) (f : ι → ι') : aux_sym_384 (fun _ : ι => n) → aux_sym_384 (fun _ : ι' => n) :=
  aux_decl_674 (h_step_5712 := fun _ : ι => n) (dep := fun _ : ι' => n) f fun _ => rfl

theorem witt_alg_hom_of_mvpoly_lem_3 (f : ι → ι') (ρ₀ : MvPolynomial ι ℤ) :
    WittVector.map (rename (aux_decl_902 n f) : AuxNs1114 p n ι →ₐ[aux_sym_1256.aux_sym_7932 p] AuxNs1114 p n ι').toRingHom (symbol p n ρ₀) =
      symbol p n (rename f ρ₀) := by
  rw [symbol, symbol, eval₂_comp_left, eval₂_rename]
  congr 1
  · exact RingHom.ext_int _ _
  · funext l
    exact witt_alg_hom_lem (p := p) (K := aux_sym_1256.aux_sym_7932 p) (h_step_5712 := fun _ : ι => n) (dep := fun _ : ι' => n) (φ := f)
      (fun _ => rfl) l

theorem of_mvpoly_lem_462 (f : ι → ι') (x : MvPolynomial ι K) :
    rename (aux_decl_902 n f) (aux_sym_2528 p (fun _ : ι => n) K x) = aux_sym_2528 p (fun _ : ι' => n) K (rename f x) := by
  have h : (rename (aux_decl_902 n f)).comp (aux_sym_2528 p (fun _ : ι => n) K) = (aux_sym_2528 p (fun _ : ι' => n) K).comp (rename f) := by
    refine algHom_ext fun l => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, aux_sym_2528, aux_sym_2528, aeval_X, aeval_X, map_pow]
    congr 1
    have := congrArg (fun w => WittVector.coeff w 0) (witt_alg_hom_lem (p := p) (K := K) (h_step_5712 := fun _ : ι => n)
      (dep := fun _ : ι' => n) (φ := f) (fun _ => rfl) l)
    simpa [WittVector.map_coeff] using this
  exact DFunLike.congr_fun h x

theorem of_witt_coeff_lem_3 (f : ι → ι') (g : κ → κ') (r : κ → WittVector p (AuxNs1114 p n ι)) (r' : κ' → WittVector p (AuxNs1114 p n ι'))
    (hr : ∀ i j, rename (aux_decl_902 n f) ((r i).coeff j) = (r' (g i)).coeff j) (Q : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : κ => n) :
    rename (aux_decl_902 n f) (ev (aux_sym_1256.aux_sym_7932 p) (fun _ : κ => n) r Q) =
      ev (aux_sym_1256.aux_sym_7932 p) (fun _ : κ' => n) r' (rename (aux_decl_902 n g) Q) := by
  have h : (rename (aux_decl_902 n f)).comp (ev (aux_sym_1256.aux_sym_7932 p) (fun _ : κ => n) r) =
      (ev (aux_sym_1256.aux_sym_7932 p) (fun _ : κ' => n) r').comp (rename (aux_decl_902 n g)) := by
    refine algHom_ext fun v => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, aux_lem_23598, rename_X, aux_lem_23598]
    exact hr v.1.1 v.1.2
  exact DFunLike.congr_fun h Q

theorem mem_of_witt_coeff_lem_2 (k : ℕ) (f : ι → ι') (g : κ → κ') (r : κ → WittVector p (AuxNs1114 p n ι))
    (r' : κ' → WittVector p (AuxNs1114 p n ι')) (hr : ∀ i j, rename (aux_decl_902 n f) ((r i).coeff j) = (r' (g i)).coeff j)
    (P : AuxNs1114 p n ι) (hP : P ∈ aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) n k r) :
    rename (aux_decl_902 n f) P ∈ aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) n k r' := by
  obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hP
  refine Submodule.mem_map.2 ⟨rename (aux_decl_902 n g) Q, Submodule.mem_inf.2 ⟨?_, ?_⟩, (of_witt_coeff_lem_3 f g r r' hr Q).symm⟩
  · exact aux_sym_5167.A.aux_mem_lem_1238 g (fun _ => rfl) (Submodule.mem_inf.1 hQ).1
  · exact aux_mem_lem_1915 (φ := g) (fun _ => rfl) (Submodule.mem_inf.1 hQ).2

theorem mem_of_submodule_alg_hom_lem_6 {A B : Type} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B] (φ : A →ₐ[K] B)
    {M N : Submodule K A} {M' N' : Submodule K B} (hM : ∀ x ∈ M, φ x ∈ M') (hN : ∀ x ∈ N, φ x ∈ N')
    {x : A} (hx : x ∈ M * N) : φ x ∈ M' * N' := by
  have h := Submodule.mem_map_of_mem (f := φ.toLinearMap) hx
  rw [Submodule.map_mul] at h
  exact mul_le_mul' ((Submodule.map_le_iff_le_comap (f := φ.toLinearMap)).2 fun y hy => hM y hy)
    ((Submodule.map_le_iff_le_comap (f := φ.toLinearMap)).2 fun y hy => hN y hy) h

theorem eval_lem_25 (ρ₀ : MvPolynomial ι ℤ) :
    eval₂ (WittVector.map C) (aux_sym_3790 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p)) (map (Int.castRingHom (aux_sym_10058.AuxNs265 p)) ρ₀) =
      symbol p n ρ₀ := by
  rw [eval₂_map, symbol]
  congr 1
  exact RingHom.ext_int _ _

end AuxNs6042

open AuxNs6042 in
theorem aux_lem_26063 : AuxNs6042 := by
  intro p _ n k ι ι' κ κ' f g ρ ρ' u u' e τ' γ hρ hu he φ
  have hφ : φ = rename (aux_decl_902 n f) := by
    have h := aux_lem_6972 (p := p) (K := aux_sym_1256.aux_sym_7932 p) (h_step_5712 := fun _ : ι => n) (dep := fun _ : ι' => n) (φ := f)
      (fun _ => rfl)
    exact h
  have hr : ∀ i j, rename (aux_decl_902 n f) ((symbol p n (ρ i)).coeff j) = (symbol p n (ρ' (g i))).coeff j := by
    intro i j
    rw [hρ, ← witt_alg_hom_of_mvpoly_lem_3 f (ρ i), WittVector.map_coeff]
    rfl
  have hrel : ∀ P ∈ submoduleDef_112 p n k ρ, φ P ∈ submoduleDef_112 p n k ρ' := by
    intro P hP
    rw [hφ]
    exact mem_of_submodule_alg_hom_lem_6 _ (mem_of_witt_coeff_lem_2 k f g _ _ hr) (fun x hx => aux_mem_lem_1915 (φ := f) (fun _ => rfl) hx) hP
  refine ⟨hrel, fun x => ?_, fun D P hP => ?_, fun P hP => ?_⟩
  · rw [hφ, aux_sym_9980, aux_sym_9980, of_mvpoly_lem_462, map_rename]
  · rw [hφ]
    exact aux_mem_lem_1915 (φ := f) (fun _ => rfl) hP
  · rw [hφ]
    have hr' : ∀ i j, rename (aux_decl_902 n f) ((eval₂ (WittVector.map C) (aux_sym_3790 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p))
        (map (Int.castRingHom (aux_sym_10058.AuxNs265 p)) (ρ i))).coeff j) =
        (eval₂ (WittVector.map C) (aux_sym_3790 p (fun _ : ι' => n) (aux_sym_1256.aux_sym_7932 p))
          (map (Int.castRingHom (aux_sym_10058.AuxNs265 p)) (ρ' (g i)))).coeff j := by
      intro i j
      rw [eval_lem_25, eval_lem_25]
      exact hr i j
    have hU : rename (aux_decl_902 n f) (aux_sym_2528 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p) (X u)) =
        aux_sym_2528 p (fun _ : ι' => n) (aux_sym_1256.aux_sym_7932 p) (X (f u)) := by
      rw [of_mvpoly_lem_462, rename_X]
    simp only [aux_sym_10058.wittMvpolySubmoduleDef_24, null, bot_sup_eq, sup_bot_eq, Submodule.mem_inf, Submodule.mem_iInf, hu, he,
      pow_one] at hP ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := hP
    refine ⟨⟨aux_mem_lem_1915 (φ := f) (fun _ => rfl) h1, aux_mem_lem_1915 (φ := f) (fun _ => rfl) h2⟩, fun _ => ?_⟩
    refine mem_of_submodule_alg_hom_lem_6 _ (fun x hx => ?_) (fun x hx => aux_mem_lem_1915 (φ := f) (fun _ => rfl) hx) (h3 ())
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
    rw [map_add]
    refine Submodule.add_mem_sup ?_ (mem_of_witt_coeff_lem_2 k f g _ _ hr' z hz)
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
    rw [map_smul, hU]
    exact Submodule.smul_mem _ a (Submodule.mem_span_singleton_self _)

end aux_sym_5167.Flat

import Proofs.General.AuxDefs6
import Proofs.MvPolynomial.MvpolyMatrixDetNeZero2

set_option autoImplicit false

noncomputable section

open MvPolynomial aux_sym_4033

namespace aux_sym_7646

theorem aux_lem_18400 : AuxStruct206 → auxDef_2363 → submoduleDef_39 := by
  intro k aux_sym_6129 s N n d a b L _ _ O F h_step_39632 hprim f
  classical
  obtain ⟨G, hFG, hG⟩ := aux_sym_6129 s N n d a b L _ h_step_39632
  obtain ⟨⟨e, -, he⟩, h_step_28922⟩ := k.aux_sym_6351 s N d
  have hinj : Function.Injective O.subtype := Subtype.val_injective
  have hmul : auxDef_4469 d F := by
    have h := h_step_39632.aux_sym_3079
    unfold auxDef_4469 at h ⊢
    rwa [support_map_of_injective _ hinj] at h
  have aux_sym_5060 : ∀ β, map O.subtype (aux_sym_6351 d F β) = aux_sym_6351 d (map O.subtype F) β := fun β => by
    refine MvPolynomial.ext _ _ fun α => ?_
    rw [coeff_map, he, he, coeff_map]
  constructor
  · intro hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨β, rfl⟩ := hx
      refine ⟨?_, (h_step_28922 O F hmul).1 β⟩
      rw [aux_sym_5060]
      exact (k.sat N L _).1 (Ideal.subset_span ⟨β, rfl⟩)
    | zero => exact ⟨by rw [map_zero]; exact Ideal.zero_mem _, isHomogeneous_zero _ _ _⟩
    | add x y _ _ hx hy => exact ⟨by rw [map_add]; exact Ideal.add_mem _ hx.1 hy.1, hx.2.add hy.2⟩
    | smul c x _ hx =>
      rw [smul_eq_C_mul]
      exact ⟨by rw [map_mul]; exact Ideal.mul_mem_left _ _ hx.1, hx.2.C_mul c⟩
  · rintro ⟨hf, hfd⟩
    have h_step_43943 : ∀ j, (G j).IsHomogeneous d := fun j => ((hG _).1 (Submodule.subset_span ⟨j, rfl⟩)).2
    obtain ⟨-, -, -, -, h5, aux_sym_10106, -⟩ := k.aux_sym_3187 s N d L G h_step_43943
    have aux_sym_8036 : aux_sym_3187 G ≠ 0 := hFG ▸ h_step_39632.ne
    have hli : ∀ u : Fin (s + 1) → L, ∑ j, u j • G j = 0 → u = 0 := fun u hu => by
      funext j
      have h1 := aux_sym_10106 (Matrix.updateRow 1 j u)
      have h2 := aux_sym_10106 (Matrix.updateRow 1 j 0)
      have h3 : (fun j' => ∑ i, Matrix.updateRow (1 : Matrix (Fin (s + 1)) (Fin (s + 1)) L) j u j' i • G i) =
          fun j' => ∑ i, Matrix.updateRow (1 : Matrix (Fin (s + 1)) (Fin (s + 1)) L) j 0 j' i • G i := by
        funext j'
        by_cases hj : j' = j
        · subst hj
          simp [hu]
        · simp only [Matrix.updateRow_ne hj]
      rw [h3, h2, AuxNs6148.matrix_det_eq_lem_76, AuxNs6148.matrix_det_eq_lem_76] at h1
      exact (C_injective _ _ (mul_right_cancel₀ aux_sym_8036 h1)).symm
    have hfin : (Set.range fun α : Fin (s + 1) → Fin N →₀ ℕ =>
        (Matrix.of fun j l => (G j).coeff (α l)).det).Finite := by
      refine (AuxNs6148.coeff_lem_7 (aux_sym_3187 G)).subset ?_
      rintro _ ⟨α, rfl⟩
      exact h5 α
    obtain ⟨α, G₀, aux_sym_7472, aux_sym_4200⟩ := AuxNs6148.aux_sym_8234 O G hli hfin
    have hd' : ∀ l, (aux_sym_10091 O.subtype G₀ l).IsHomogeneous d := fun l => ((hG _).1 (aux_sym_7472 l)).2
    have hd₀ : ∀ l, (G₀ l).IsHomogeneous d := fun l => IsHomogeneous.of_map hinj (hd' l)
    obtain ⟨-, -, -, aux_sym_10718, -, -, aux_sym_421, -⟩ := k.aux_sym_3187 s N d O G₀ hd₀
    obtain ⟨-, -, -, -, -, aux_sym_4651, -⟩ := k.aux_sym_3187 s N d L _ hd'
    obtain ⟨γ₀, h_step_41139⟩ := h5 α
    obtain ⟨u, hF⟩ : ∃ u : O, F = C u * aux_sym_3187 G₀ := by
      refine ⟨F.coeff γ₀, map_injective _ hinj ?_⟩
      rw [map_mul, map_C, aux_sym_421, ← coeff_map O.subtype F γ₀, hFG, h_step_41139, ← aux_sym_4651]
      congr 1
      funext j
      exact aux_sym_4200 _ (Submodule.subset_span ⟨j, rfl⟩)
    obtain ⟨γ, hγ⟩ := hprim.2
    rw [coeff_map] at hγ
    obtain ⟨v, aux_sym_6589⟩ := ((O.valuation_eq_one_iff (F.coeff γ)).2 hγ).exists_left_inv
    have aux_sym_9897 : ∀ x ∈ Submodule.span O (Set.range (aux_sym_6351 d (aux_sym_3187 G₀))),
        u • x ∈ Submodule.span O (Set.range (aux_sym_6351 d F)) := fun x hx => by
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨β, rfl⟩ := hx
        refine Submodule.subset_span ⟨β, MvPolynomial.ext _ _ fun δ => ?_⟩
        rw [coeff_smul, he, he, smul_eq_mul, ← coeff_C_mul, ← hF]
      | zero =>
        rw [smul_zero]
        exact zero_mem _
      | add x y _ _ hx hy =>
        rw [smul_add]
        exact add_mem hx hy
      | smul c x _ hx =>
        rw [smul_comm]
        exact Submodule.smul_mem _ _ hx
    have hG₀ : ∀ l, G₀ l ∈ Submodule.span O (Set.range (aux_sym_6351 d F)) := fun l => by
      have h := aux_sym_9897 _ (aux_sym_10718 γ l)
      rw [smul_smul, ← coeff_C_mul, ← hF] at h
      have h' := Submodule.smul_mem _ v h
      rwa [smul_smul, aux_sym_6589, one_smul] at h'
    have hf₀ : f = ∑ l, f.coeff (α l) • G₀ l := by
      refine map_injective _ hinj (Eq.trans (aux_sym_4200 _ ((hG _).2 ⟨hf, hfd.map _⟩)) ?_)
      rw [map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [smul_eq_C_mul, smul_eq_C_mul, map_mul, map_C, coeff_map]
    rw [hf₀]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (hG₀ l)

end aux_sym_7646

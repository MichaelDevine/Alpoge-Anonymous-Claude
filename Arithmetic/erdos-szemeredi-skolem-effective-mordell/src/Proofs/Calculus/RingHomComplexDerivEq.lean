import Proofs.MvPolynomial.MvpolyRingHomAlgHomDefs2
import Proofs.IntermediateField.IntermediateFieldMvpolyRingHom12
import Proofs.MvPolynomial.MvpolyPolyFinrank11
import Proofs.Scheme.SchemeMvpolyRingHom

namespace aux_sym_1701

open AuxNs1944
variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E'] [NormedSpace ℂ E']
  {e : aux_sym_4014 →+* ℂ} {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J] [DecidableEq J] {Λ : AddSubgroup E}
  {Λ' : AddSubgroup E'} {f : E → ι → ℂ} {f' : E' → κ → ℂ} {K : AuxStruct297}

omit [Fintype ι] in
theorem finset_prod_eq_of_complex_lem_4 (a : J → ι → ℂ) (x : J → ι) (j : J) (i : ι) :
    ∏ k, a k (Function.update x j i k) = a j i * ∏ k ∈ Finset.univ.erase j, a k (x k) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]

omit [Fintype ι] in
theorem complex_prod_iff_lem {a b : J → ι → ℂ} (ha : ∀ j, a j ≠ 0) :
    (∃ c : ℂ, (fun x : J → ι => ∏ j, a j (x j)) = c • fun x : J → ι => ∏ j, b j (x j)) ↔
      ∀ j, ∃ c : ℂ, a j = c • b j := by
  constructor
  · rintro ⟨c, hc⟩ j
    choose x hx using fun j => Function.ne_iff.1 (ha j)
    have A : ∏ k ∈ Finset.univ.erase j, a k (x k) ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => hx k
    refine ⟨c * (∏ k ∈ Finset.univ.erase j, b k (x k)) / ∏ k ∈ Finset.univ.erase j, a k (x k),
      funext fun i => ?_⟩
    have := congrFun hc (Function.update x j i)
    simp only [Pi.smul_apply, smul_eq_mul, finset_prod_eq_of_complex_lem_4] at this
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff A, this]
    ring
  · intro h
    choose c hc using h
    exact ⟨∏ j, c j, funext fun x => by simp [hc, Finset.prod_mul_distrib]⟩

theorem complex_deriv_mem_of_finset_lem_6 {α : Type} (s : Finset α) {g : α → E → ℂ} (h : ∀ a, Differentiable ℂ (g a)) :
    Differentiable ℂ fun z => ∏ a ∈ s, g a z := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp only [Finset.prod_cons]; exact (h a).mul ih

theorem prod_lem_29 (h : AuxNs104 e Λ f) : AuxNs104 e (AddSubgroup.pi Set.univ fun _ : J => Λ)
    fun (z : J → E) (x : J → ι) => ∏ j, f (z j) (x j) := by
  have d : ∀ j i, Differentiable ℂ fun z : J → E => f (z j) i := fun j i =>
    (differentiable_pi.1 h.diff i).comp (differentiable_apply j)
  have aux_sym_5884 : Differentiable ℂ fun (z : J → E) (x : J → ι) => ∏ j, f (z j) (x j) :=
    differentiable_pi.2 fun x => complex_deriv_mem_of_finset_lem_6 _ fun j => d j _
  refine ⟨aux_sym_5884, fun z => ?_, fun z w => ?_, fun z t c k => ?_, ?_, fun z n hn hz => ?_⟩
  · choose x hx using fun j => Function.ne_iff.1 (h.ne (z j))
    exact Function.ne_iff.2 ⟨x, Finset.prod_ne_zero_iff.2 fun k _ => hx k⟩
  · rw [complex_prod_iff_lem fun j => h.ne (z j)]
    simp [h.inj, AddSubgroup.mem_pi]
  · funext j
    choose x hx using fun j => Function.ne_iff.1 (h.ne (z j))
    have A : ∏ k ∈ Finset.univ.erase j, f (z k) (x k) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun k _ => hx k
    have h_step_44952 := (complex_deriv_mem_of_finset_lem_6 (Finset.univ.erase j) (fun k => d k (x k)) z).hasFDerivAt
    generalize fderiv ℂ (fun z : J → E => ∏ k ∈ Finset.univ.erase j, f (z k) (x k)) z = H at h_step_44952
    refine h.aux_sym_8220 (z j) (t j) (c - H t / ∏ k ∈ Finset.univ.erase j, f (z k) (x k)) (funext fun i => ?_)
    have a := hasFDerivAt_pi'.1 (aux_sym_5884 z).hasFDerivAt (Function.update x j i)
    have b := ((hasFDerivAt_pi'.1 (h.diff (z j)).hasFDerivAt i).comp z
      (hasFDerivAt_apply (𝕜 := ℂ) j z)).fun_mul h_step_44952
    simp only [finset_prod_eq_of_complex_lem_4] at a
    have aux_sym_5336 := DFunLike.congr_fun (a.unique b) t
    have aux_sym_5555 := congrFun k (Function.update x j i)
    simp only [Pi.smul_apply, smul_eq_mul, finset_prod_eq_of_complex_lem_4] at aux_sym_5555
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, aux_sym_5555,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      Function.comp_apply] at aux_sym_5336
    rw [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination -aux_sym_5336
  · obtain ⟨C, c1, c2⟩ := h.aux_sym_1588
    refine ⟨Set.pi Set.univ fun _ => C, isCompact_univ_pi fun _ => c1, fun z => ?_⟩
    choose w aux_sym_3055 aux_sym_2416 using fun j => c2 (z j)
    exact ⟨w, fun j _ => aux_sym_3055 j, fun j _ => aux_sym_2416 j⟩
  · choose c y hy using fun j => h.alg (z j) n hn (hz j trivial)
    exact ⟨∏ j, c j, fun x => ∏ j, y j (x j), funext fun x => by
      simp [hy, Finset.prod_mul_distrib]⟩

end aux_sym_1701

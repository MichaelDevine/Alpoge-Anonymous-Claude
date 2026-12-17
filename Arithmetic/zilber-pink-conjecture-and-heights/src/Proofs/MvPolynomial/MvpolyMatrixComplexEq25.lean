import Proofs.NumberField.NumberFieldMvpolyPoly134

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.Z.aux_sym_6867
open Matrix MvPolynomial Filter Topology Metric
variable {s N i : ℕ} {A : aux_sym_8737 s → Fin s → aux_sym_8737 s} {p : aux_sym_8737 s} {f g : aux_sym_8737 s → ℂ}

theorem aux_sym_387 (l l' : List (Fin s)) (f : aux_sym_8737 s → ℂ) : aux_sym_1254 A (l ++ l') f = aux_sym_1254 A l (aux_sym_1254 A l' f) := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (fun g p => fderiv ℂ g p (A p a)) ih
theorem aux_sym_6874 (h : f =ᶠ[𝓝 p] g) (l : List (Fin s)) : aux_sym_1254 A l f =ᶠ[𝓝 p] aux_sym_1254 A l g := by
  induction l with
  | nil => exact h
  | cons a l ih => exact (ih.fderiv (𝕜 := ℂ)).mono fun x e => DFunLike.congr_fun e _
theorem aux_sym_5420 (hA : AnalyticAt ℂ A p) (hf : AnalyticAt ℂ f p) (l : List (Fin s)) : AnalyticAt ℂ (aux_sym_1254 A l f) p := by
  induction l with
  | nil => exact hf
  | cons a l ih => exact (ih.fderiv.contDiffAt.clm_apply (n := ⊤) (analyticAt_pi_iff.1 hA a).contDiffAt).analyticAt
theorem aux_sym_7311 {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {f : aux_sym_8737 s → F} (hf : AnalyticAt ℂ f p) :
    ∀ᶠ x in 𝓝 p, DifferentiableAt ℂ f x := hf.eventually_analyticAt.mono fun _ h => h.differentiableAt
theorem aux_sym_378 {ι : Type} (T : Finset ι) (c : ι → ℂ) {f : ι → aux_sym_8737 s → ℂ} (hA : AnalyticAt ℂ A p) (hf : ∀ j ∈ T, AnalyticAt ℂ (f j) p)
    (l : List (Fin s)) : aux_sym_1254 A l (fun w => ∑ j ∈ T, c j * f j w) =ᶠ[𝓝 p] fun w => ∑ j ∈ T, c j * aux_sym_1254 A l (f j) w := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    filter_upwards [ih.fderiv (𝕜 := ℂ), (eventually_all_finset T).2 fun j m => aux_sym_7311 (aux_sym_5420 hA (hf j m) l)] with x e d
    refine (DFunLike.congr_fun e _).trans ?_
    rw [fderiv_fun_sum fun j m => (d j m).const_mul _, ContinuousLinearMap.sum_apply]
    exact Finset.sum_congr rfl fun j m => by rw [fderiv_const_mul (d j m)]; rfl
theorem add (hA : AnalyticAt ℂ A p) (hf : AnalyticAt ℂ f p) (hg : AnalyticAt ℂ g p) (l : List (Fin s)) :
    aux_sym_1254 A l (fun w => f w + g w) p = aux_sym_1254 A l f p + aux_sym_1254 A l g p := by
  simpa using (aux_sym_378 Finset.univ (fun _ => 1) (f := ![f, g]) hA (by simp [hf, hg]) l).self_of_nhds
theorem aux_lem_3202 (hf : AnalyticAt ℂ f p) (hg : AnalyticAt ℂ g p) (a : Fin s) :
    aux_sym_1254 A [a] (fun w => f w * g w) =ᶠ[𝓝 p] fun w => aux_sym_1254 A [a] f w * g w + f w * aux_sym_1254 A [a] g w := by
  filter_upwards [aux_sym_7311 hf, aux_sym_7311 hg] with x d e
  show fderiv ℂ (fun w => f w * g w) x (A x a) = fderiv ℂ f x (A x a) * g x + f x * fderiv ℂ g x (A x a)
  rw [fderiv_fun_mul d e, add_comm, mul_comm]; rfl
theorem aux_lem_10864 (L : aux_sym_8737 N →L[ℂ] ℂ) (v : aux_sym_8737 N) : L v = ∑ j, L (Pi.single j 1) * v j := by
  conv_lhs => rw [pi_eq_sum_univ' v, map_sum]
  simp only [map_smul, smul_eq_mul, mul_comm]
theorem aux_decl_49 {z : aux_sym_8737 s → aux_sym_8737 N} {F : aux_sym_8737 N → ℂ} (hz : AnalyticAt ℂ z p) (hF : AnalyticAt ℂ F (z p)) (c : aux_sym_8737 N) (a : Fin s) :
    aux_sym_1254 A [a] (fun w => F (z w)) =ᶠ[𝓝 p] fun w => ∑ j, aux_sym_1254 (aux_sym_8325 N) [j] F (z w) * aux_sym_1254 A [a] (fun w => z w j - c j) w := by
  filter_upwards [aux_sym_7311 hz, hz.continuousAt.eventually (aux_sym_7311 hF)] with x d e
  show fderiv ℂ (F ∘ z) x (A x a) = ∑ j, fderiv ℂ F (z x) (Pi.single j 1) * fderiv ℂ (fun w => z w j - c j) x (A x a)
  rw [fderiv_comp x e d, ContinuousLinearMap.comp_apply, aux_lem_10864]
  exact Finset.sum_congr rfl fun j _ => by rw [fderiv_sub_const, fderiv_apply d]; rfl
theorem aux_decl_290 (hf : AnalyticAt ℂ f p) {l l' : List (Fin s)} (h : l.Perm l') : aux_sym_1254 (aux_sym_8325 s) l f =ᶠ[𝓝 p] aux_sym_1254 (aux_sym_8325 s) l' f := by
  induction h with
  | nil => rfl
  | cons a _ ih => exact aux_sym_6874 ih [a]
  | swap a b l =>
    filter_upwards [(aux_sym_5420 (A := aux_sym_8325 s) analyticAt_const hf l).eventually_analyticAt] with x e
    have k : ∀ a b, aux_sym_1254 (aux_sym_8325 s) (b :: a :: l) f x = fderiv ℂ (fderiv ℂ (aux_sym_1254 (aux_sym_8325 s) l f)) x (Pi.single b 1) (Pi.single a 1) :=
      fun a b => (DFunLike.congr_fun (fderiv_clm_apply e.fderiv.differentiableAt (differentiableAt_const (Pi.single a 1)))
        (Pi.single b 1)).trans (by simp)
    rw [k, k]
    exact e.contDiffAt.isSymmSndFDerivAt le_rfl _ _
  | trans _ _ a b => exact a.trans b
variable {x y : ℝ}
theorem norm_iff_lem_15 : AuxNs251 A 0 f p x ↔ ‖f p‖ ≤ x :=
  ⟨fun h => h [] le_rfl, fun h l e => by rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.1 e)]; exact h⟩
theorem norm_iff_lem_27 : AuxNs251 A (i + 1) f p x ↔ ‖f p‖ ≤ x ∧ ∀ a, AuxNs251 A i (aux_sym_1254 A [a] f) p x := by
  refine ⟨fun h => ⟨h [] (Nat.zero_le _), fun a l e => aux_sym_387 l [a] f ▸ h (l ++ [a]) (by simpa using e)⟩, fun h l e => ?_⟩
  induction l using List.reverseRecOn with
  | nil => exact h.1
  | append_singleton l a _ => rw [aux_sym_387]; exact h.2 a l (by simpa using e)
theorem of_nhds_lem_5 (e : f =ᶠ[𝓝 p] g) (h : AuxNs251 A i g p x) : AuxNs251 A i f p x := fun l a => by rw [(aux_sym_6874 e l).self_of_nhds]; exact h l a
theorem of_complex_analytic_lem_5 (hA : AnalyticAt ℂ A p) (hf : AnalyticAt ℂ f p) (hg : AnalyticAt ℂ g p) (a : AuxNs251 A i f p x) (b : AuxNs251 A i g p y) :
    AuxNs251 A i (fun w => f w * g w) p (2 ^ i * (x * y)) := by
  have k : ‖f p * g p‖ ≤ x * y := norm_mul_le_of_le (a [] (Nat.zero_le _)) (b [] (Nat.zero_le _))
  induction i generalizing f g with
  | zero => exact norm_iff_lem_15.2 (k.trans_eq (by simp))
  | succ i ih =>
    refine norm_iff_lem_27.2 ⟨k.trans (le_mul_of_one_le_left ((norm_nonneg _).trans k) (one_le_pow₀ one_le_two)),
      fun c => of_nhds_lem_5 (aux_lem_3202 hf hg c) fun l e => ?_⟩
    rw [add hA ((aux_sym_5420 hA hf _).fun_mul hg) (hf.fun_mul (aux_sym_5420 hA hg _)), pow_succ', mul_assoc, two_mul]
    exact norm_add_le_of_le (ih (aux_sym_5420 hA hf _) hg ((norm_iff_lem_27.1 a).2 c) (fun l e => b l (e.trans i.le_succ))
      (norm_mul_le_of_le (a [c] (by simp)) (b [] (Nat.zero_le _))) l e) (ih hf (aux_sym_5420 hA hg _) (fun l e => a l (e.trans i.le_succ))
        ((norm_iff_lem_27.1 b).2 c) (norm_mul_le_of_le (a [] (Nat.zero_le _)) (b [c] (by simp))) l e)

end aux_sym_6671.Z.aux_sym_6867

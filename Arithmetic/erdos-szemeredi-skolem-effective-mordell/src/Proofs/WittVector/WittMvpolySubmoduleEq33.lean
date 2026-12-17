module
public import Proofs.WittVector.WittMvpolyIdeal9
public import Proofs.WittVector.WittMvpolyAlgHom5

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

theorem eq_of_witt_prime_lem_2 {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {dep : ι → ℕ} {n : ℕ}
    {f g : WittVector p (AuxStruct4 K dep)} (h : ∀ j < n, f.coeff j = g.coeff j) (t : ℝ) :
    wittIdealPrimeDef p K dep n f t = wittIdealPrimeDef p K dep n g t := by
  have he : ev K (fun _ : Unit => n) (fun _ => f) = ev K (fun _ : Unit => n) (fun _ => g) := by
    refine MvPolynomial.algHom_ext fun v => ?_
    simp only [ev, aeval_X]
    exact h _ v.2
  unfold wittIdealPrimeDef
  rw [he]

private theorem aux_le_lem_5385 {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {dep : ι → ℕ} {n : ℕ}
    (f : WittVector p (AuxStruct4 K dep)) {t t' : ℝ} (h : t ≤ t') : wittIdealPrimeDef p K dep n f t' ≤ wittIdealPrimeDef p K dep n f t := by
  unfold wittIdealPrimeDef
  exact Ideal.span_mono (SetLike.coe_subset_coe.2 (Submodule.map_mono fun Q hQ =>
    aux_iff_lem_1923.2 fun a ha => h.trans (aux_iff_lem_1923.1 hQ a ha)))

theorem of_mvpoly_prime_lem_2 {p : ℕ} [Fact p.Prime] (n : ℕ) (f : MvPolynomial (Fin 2) (aux_sym_1256.aux_sym_7932 p)) :
    algHomPrimeDef_2 p n (aux_sym_2528 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) f) =
      aux_sym_2528 p (fun _ : Fin 3 => n) (aux_sym_1256.aux_sym_7932 p) (rename Fin.castSucc f) := by
  have he : (algHomPrimeDef_2 p n).comp (aux_sym_2528 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p)) =
      (aux_sym_2528 p (fun _ : Fin 3 => n) (aux_sym_1256.aux_sym_7932 p)).comp (rename Fin.castSucc) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    by_cases hn : 0 < n
    · simp only [AlgHom.comp_apply, aux_sym_2528, aeval_X, rename_X, aux_sym_3790, WittVector.coeff_mk, auxDef_9200, dif_pos hn, map_pow, algHomPrimeDef_2]
      exact congrArg (· ^ p ^ (n - 1)) (rename_X _ _)
    · simp [aux_sym_2528, aux_sym_3790, WittVector.coeff_mk, auxDef_9200, hn]
  exact DFunLike.congr_fun he f

theorem mem_of_prime_lem_76 {p : ℕ} [Fact p.Prime] {n : ℕ} {ω : Fin 3 → ℝ} {γ : ℝ} {P : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n)}
    (h : P ∈ submoduleDef_45 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) (fun i => ω (Fin.castSucc i)) γ) :
    algHomPrimeDef_2 p n P ∈ submoduleDef_45 p (fun _ : Fin 3 => n) (aux_sym_1256.aux_sym_7932 p) ω γ := by
  exact AuxNs2270.aux_mem_lem_1915 (φ := Fin.castSucc) (fun _ => rfl) h

theorem mem_of_prime_lem_46 {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {dep : ι → ℕ} (ω : ι → ℝ) {l : ι}
    (hl : 1 ≤ dep l) : aux_sym_2528 p dep K (X l) ∈ submoduleDef_85 p dep K ω (ω l) := by
  have aux_sym_6589 : 0 < dep l := hl
  have hb : aux_sym_2528 p dep K (X l) = X (⟨(l, 0), aux_sym_6589⟩ : aux_sym_384 dep) ^ p ^ (dep l - 1) := by
    rw [aux_sym_2528, aeval_X]
    simp only [aux_sym_3790, WittVector.coeff_mk, dif_pos aux_sym_6589]
    rfl
  have hX := AuxNs2270.aux_mem_lem_684 (p := p) (K := K) (ω := ω) (⟨(l, 0), aux_sym_6589⟩ : aux_sym_384 dep) (p ^ (dep l - 1))
  have e : ((p ^ (dep l - 1) : ℕ) : ℝ) * (ω l * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ dep l)) = ω l := by
    have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    obtain ⟨m, hm⟩ : ∃ m, dep l = m + 1 := ⟨dep l - 1, by omega⟩
    rw [hm, Nat.add_sub_cancel]
    push_cast
    field_simp
    ring
  rw [hb, ← e]
  exact hX

theorem aux_mem_lem_212 {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {dep : ι → ℕ} (h0 : ∀ l, 1 ≤ dep l)
    {f : MvPolynomial ι K} {m : ℕ} (hf : f.totalDegree ≤ m) : aux_sym_2528 p dep K f ∈ submoduleDef_45 p dep K 1 m := by
  rw [← f.sum_homogeneousComponent, map_sum]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hi' : (i : ℝ) ≤ m := by
    have := Finset.mem_range.1 hi
    exact_mod_cast (by omega : i ≤ m)
  exact aux_sym_6919.2 fun a ha =>
    (aux_iff_lem_956.1 (mem_of_mvpoly_lem_114 h0 (homogeneousComponent_isHomogeneous i f)) a ha).le.trans hi'

theorem aux_le_lem_3350 {ι κ : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n k k' : ℕ}
    (r : aux_sym_3628 p κ (AuxStruct4 K fun _ : ι => n)) (h : k ≤ k') : aux_sym_8787 p K n k r ≤ aux_sym_8787 p K n k' r := by
  unfold aux_sym_8787
  refine Submodule.map_mono (inf_le_inf_left _ fun Q hQ => aux_sym_6919.2 fun a ha => (aux_sym_6919.1 hQ a ha).trans ?_)
  exact_mod_cast h

theorem mem_of_submodule_lem_61 {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {dep : ι → ℕ}
    {M : Submodule K (AuxStruct4 K dep)} {a b : ℝ} {N c : AuxStruct4 K dep} (hN : N ∈ M * submoduleDef_45 p dep K 1 a) (hc : c ∈ submoduleDef_45 p dep K 1 b) :
    N * c ∈ M * submoduleDef_45 p dep K 1 (a + b) := by
  refine Submodule.mul_induction_on (C := fun N => N * c ∈ M * submoduleDef_45 p dep K 1 (a + b)) hN
    (fun x hx y hy => ?_) (fun x y hx hy => ?_)
  · rw [mul_assoc]
    exact Submodule.mul_mem_mul hx (aux_sym_3570 hy hc)
  · rw [add_mul]
    exact add_mem hx hy

end aux_sym_5167.AuxNs191

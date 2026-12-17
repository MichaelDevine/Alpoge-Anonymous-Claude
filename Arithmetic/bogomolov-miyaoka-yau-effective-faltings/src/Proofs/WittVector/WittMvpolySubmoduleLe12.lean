import Proofs.WittVector.WittMvpolySubmoduleEq30

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.Flat.AuxNs21.AuxNs1782
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_10058
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

variable {p : ℕ} [Fact p.Prime] {ι σ 𝒲 : Type} [Fintype σ] {w : ι → ℕ} {g : σ → MvPolynomial ι ℤ} {m : σ → ℕ}
  {o : 𝒲 → σ → ℝ} {D D' E E' : ℝ} {V V' : 𝒲 → ℝ} {x y : AuxNs1114 p 2 ι}

theorem aux_lem_17059 {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') :
    submoduleDef_45 p (fun _ : ι => 2) (aux_sym_7932 p) ω γ ≤ submoduleDef_45 p (fun _ : ι => 2) (aux_sym_7932 p) ω γ' :=
  fun _ hQ a ha => (aux_sym_6919.1 hQ a ha).trans h

theorem aeval_mem_of_mvpoly_submodule_lem_3 {N : Submodule (aux_sym_7932 p) (AuxNs1114 p 2 ι)} {F : MvPolynomial (Fin 2) (aux_sym_7932 p)} {δ : ℕ}
    (hF : F.IsHomogeneous δ) (hx : x ∈ N) (hy : y ∈ N) : aeval ![x, y] F ∈ N ^ δ := by
  rw [F.as_sum, map_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  have hδ : d 0 + d 1 = δ := by
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using hF (mem_support_iff.1 hd)
  rw [aeval_monomial, ← Algebra.smul_def, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two, ← hδ, pow_add]
  exact Submodule.smul_mem _ _ (Submodule.mul_mem_mul (Submodule.pow_mem_pow N hx _) (Submodule.pow_mem_pow N hy _))

theorem aux_mem_lem_1404 (ω : ι → ℝ) : (1 : AuxNs1114 p 2 ι) ∈ submoduleDef_45 p _ (aux_sym_7932 p) ω 0 := by
  simpa using aux_mem_lem_1507 (zero_mem (submoduleDef_45 p (fun _ : ι => 2) (aux_sym_7932 p) ω 0)) 0

theorem aux_le_lem_1667 (ω : ι → ℝ) (c : ℝ) (δ : ℕ) :
    submoduleDef_45 p (fun _ : ι => 2) (aux_sym_7932 p) ω c ^ δ ≤ submoduleDef_45 p (fun _ : ι => 2) (aux_sym_7932 p) ω (δ * c) := by
  induction δ with
  | zero => simpa using Submodule.one_le.2 (aux_mem_lem_1404 ω)
  | succ δ ih =>
    rw [pow_succ, Nat.cast_succ, add_one_mul]
    exact Submodule.mul_le.2 fun _ h _ h' => aux_sym_3570 (ih h) h'

variable (p w g m o) in
def submoduleCoeffISupDef (D E : ℝ) (V : 𝒲 → ℝ) : Submodule (aux_sym_7932 p) (AuxNs1114 p 2 ι) :=
  ⨆ (a : σ → ℕ) (_ : ((∑ s, a s : ℕ) : ℝ) ≤ p * D) (_ : ∀ v, V v * p ≤ ∑ s, a s * o v s),
    Submodule.span (aux_sym_7932 p) {∏ s, (symbol p 2 (g s)).coeff 0 ^ a s} *
      (submoduleDef_45 p _ _ 1 D ⊓ submoduleDef_45 p _ _ (fun l => (w l : ℝ)) (E - (∑ s, a s * m s : ℕ) / p))

variable (p w g m o) in
def submoduleDef_104 (D E : ℝ) (V : 𝒲 → ℝ) : Submodule (aux_sym_7932 p) (AuxNs1114 p 2 ι) :=
  submoduleCoeffISupDef p w g m o (D / p) (E / p) fun v => V v / p

theorem aux_le_lem_4026 (k : ℕ) : submoduleCoeffISupDef p w g m o k E V ≤ mvpolySubmoduleCoeffDef p w g m o k E V :=
  iSup_le fun a => iSup_le fun ha => iSup_le fun aux_sym_6589 =>
    le_iSup_of_le a (le_iSup_of_le (by exact_mod_cast ha) (le_iSup_of_le aux_sym_6589 le_rfl))

theorem aux_lem_21687 (hx : x ∈ submoduleCoeffISupDef p w g m o D E V) (hD : D ≤ D') (hE : E ≤ E') (hV : ∀ v, V' v ≤ V v) :
    x ∈ submoduleCoeffISupDef p w g m o D' E' V' := by
  refine (show submoduleCoeffISupDef p w g m o D E V ≤ _ from iSup_le fun a => iSup_le fun ha => iSup_le fun aux_sym_6589 => ?_) hx
  refine le_iSup_of_le a (le_iSup_of_le (ha.trans (mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg p))) (le_iSup_of_le
    (fun v => (mul_le_mul_of_nonneg_right (hV v) (Nat.cast_nonneg p)).trans (aux_sym_6589 v)) ?_))
  exact Submodule.mul_le.2 fun x hx y hy => Submodule.mul_mem_mul hx
    (inf_le_inf (aux_lem_17059 hD) (aux_lem_17059 (by linarith)) hy)

theorem aux_mem_lem_2682 (hx : x ∈ submoduleCoeffISupDef p w g m o D E V) (hy : y ∈ submoduleCoeffISupDef p w g m o D' E' V') :
    x * y ∈ submoduleCoeffISupDef p w g m o (D + D') (E + E') fun v => V v + V' v := by
  refine (show submoduleCoeffISupDef p w g m o D E V * submoduleCoeffISupDef p w g m o D' E' V' ≤ _ from ?_) (Submodule.mul_mem_mul hx hy)
  simp only [submoduleCoeffISupDef, Submodule.iSup_mul, Submodule.mul_iSup]
  refine iSup_le fun a => iSup_le fun ha => iSup_le fun aux_sym_6589 => iSup_le fun a' => iSup_le fun ha' => iSup_le fun hv' => ?_
  refine le_iSup_of_le (a + a') (le_iSup_of_le ?_ (le_iSup_of_le ?_ ?_))
  · simp only [Pi.add_apply, Finset.sum_add_distrib, Nat.cast_add]
    linarith
  · intro v
    simp only [Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]
    linarith [aux_sym_6589 v, hv' v]
  · rw [mul_mul_mul_comm, Submodule.span_mul_span, Set.singleton_mul_singleton]
    rw [show (∏ s, (symbol p 2 (g s)).coeff 0 ^ a' s) * (∏ s, (symbol p 2 (g s)).coeff 0 ^ a s) =
      ∏ s, (symbol p 2 (g s)).coeff 0 ^ (a + a') s by
        simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib, mul_comm]]
    refine Submodule.mul_le.2 fun x hx y hy => Submodule.mul_mem_mul hx ?_
    refine Submodule.mul_induction_on hy (fun q hq q' hq' => Submodule.mem_inf.2 ⟨aux_sym_3570 hq.1 hq'.1, ?_⟩)
      (fun _ _ => Submodule.add_mem _)
    refine aux_lem_17059 (le_of_eq ?_) (aux_sym_3570 hq.2 hq'.2)
    push_cast [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring

theorem aux_mem_lem_518 (hD : 0 ≤ D) (h : x ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 D) (h' : x ∈ submoduleDef_45 p _ (aux_sym_7932 p) (fun l => (w l : ℝ)) E) :
    x ∈ submoduleCoeffISupDef p w g m o D E fun _ => 0 := by
  refine Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem (by simpa using mul_nonneg (Nat.cast_nonneg p) hD)
    (Submodule.mem_iSup_of_mem (by simp) ?_))
  rw [← one_mul x]
  exact Submodule.mul_mem_mul (Submodule.subset_span (by simp)) ⟨h, by simpa using h'⟩

theorem aux_le_lem_10042 (δ : ℕ) : submoduleCoeffISupDef p w g m o D E V ^ δ ≤ submoduleCoeffISupDef p w g m o (δ * D) (δ * E) fun v => δ * V v := by
  induction δ with
  | zero => simpa using Submodule.one_le.2 (aux_mem_lem_518 le_rfl (aux_mem_lem_1404 _) (aux_mem_lem_1404 _))
  | succ δ ih =>
    simp only [pow_succ, Nat.cast_succ, add_one_mul]
    exact Submodule.mul_le.2 fun _ h _ h' => aux_mem_lem_2682 (ih h) h'

theorem aux_mem_lem_2051 (hx : x ∈ submoduleCoeffISupDef p w g m o D E V) (δ : ℕ) :
    x ^ δ ∈ submoduleCoeffISupDef p w g m o (δ * D) (δ * E) fun v => δ * V v :=
  aux_le_lem_10042 δ (Submodule.pow_mem_pow _ hx δ)

theorem aux_mem_lem_2421 (hx : x ∈ submoduleDef_104 p w g m o D E V) (hD : D ≤ D') (hE : E ≤ E') (hV : ∀ v, V' v ≤ V v) :
    x ∈ submoduleDef_104 p w g m o D' E' V' :=
  aux_lem_21687 hx (div_le_div_of_nonneg_right hD (Nat.cast_nonneg p)) (div_le_div_of_nonneg_right hE (Nat.cast_nonneg p))
    fun v => div_le_div_of_nonneg_right (hV v) (Nat.cast_nonneg p)

theorem aux_lem_195 (hx : x ∈ submoduleDef_104 p w g m o D E V) (hy : y ∈ submoduleDef_104 p w g m o D' E' V') :
    x * y ∈ submoduleDef_104 p w g m o (D + D') (E + E') fun v => V v + V' v := by
  simpa only [submoduleDef_104, add_div] using aux_mem_lem_2682 hx hy

theorem aux_lem_3189 (hx : x ∈ submoduleDef_104 p w g m o D E V) (δ : ℕ) :
    x ^ δ ∈ submoduleDef_104 p w g m o (δ * D) (δ * E) fun v => δ * V v := by
  simpa only [submoduleDef_104, mul_div_assoc] using aux_mem_lem_2051 hx δ

theorem aux_le_lem_7670 : submoduleDef_104 p w g m o D E V ^ p ≤ submoduleCoeffISupDef p w g m o D E V := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simpa only [submoduleDef_104, mul_div_cancel₀ _ hp] using
    aux_le_lem_10042 (p := p) (w := w) (g := g) (m := m) (o := o) (D := D / p) (E := E / p) (V := fun v => V v / p) p

theorem aux_sym_5596 (hx : x ∈ submoduleDef_104 p w g m o D E V) : x ^ p ∈ submoduleCoeffISupDef p w g m o D E V :=
  aux_le_lem_7670 (Submodule.pow_mem_pow _ hx p)

theorem aux_mem_lem_39 (s : σ) : (symbol p 2 (g s)).coeff 0 ∈ submoduleDef_104 p w g m o 1 (m s) fun v => o v s := by
  classical
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  refine Submodule.mem_iSup_of_mem (Pi.single s 1) (Submodule.mem_iSup_of_mem (by simp [hp])
    (Submodule.mem_iSup_of_mem (fun v => by simp [hp, Pi.single_apply]) ?_))
  rw [← mul_one ((symbol p 2 (g s)).coeff 0)]
  refine Submodule.mul_mem_mul (Submodule.subset_span ?_)
    ⟨aux_lem_17059 (by positivity) (aux_mem_lem_1404 _), aux_lem_17059 (by simp [Pi.single_apply]) (aux_mem_lem_1404 _)⟩
  simp [Pi.single_apply, pow_ite]

theorem coeff_mem_lem_33 (ω : ι → ℝ) (l : ι) : (symbol p 2 (X l)).coeff 0 ∈ submoduleDef_45 p _ (aux_sym_7932 p) ω (ω l / p) ∧
    (symbol p 2 (X l)).coeff 1 ∈ submoduleDef_45 p _ (aux_sym_7932 p) ω (ω l) := by
  have hX : ∀ (v : aux_sym_384 fun _ : ι => 2) {c : ℝ}, aux_sym_3308 p v = c → (X v : AuxNs1114 p 2 ι) ∈ submoduleDef_45 p _ (aux_sym_7932 p) ω (ω v.1.1 * c) :=
    fun v c h => by simpa using aux_mem_lem_1147 (p := p) (ω := ω) (γ := ω v.1.1 * c) v 1 (by rw [h, Nat.cast_one, one_mul])
  have h₀ := hX ⟨(l, 0), by norm_num⟩ (aux_lem_4912 _ rfl)
  have h₁ := hX ⟨(l, 1), by norm_num⟩ (aux_lem_20484 _ rfl)
  rw [mul_one_div] at h₀
  rw [mul_one] at h₁
  rw [mvpoly_coeff_eq_lem_54, mvpoly_coeff_eq_lem_13]
  exact ⟨h₀, h₁⟩

theorem aux_mem_lem_2114 (l : ι) : ((symbol p 2 (X l)).coeff 0 ∈ submoduleDef_104 p w g m o 1 (w l) fun _ => 0) ∧
    (symbol p 2 (X l)).coeff 1 ∈ submoduleCoeffISupDef p w g m o 1 (w l) fun _ => 0 :=
  ⟨aux_lem_21687 (aux_mem_lem_518 (D := 1 / p) (by positivity) (coeff_mem_lem_33 1 l).1 (coeff_mem_lem_33 (fun l => (w l : ℝ)) l).1)
      le_rfl le_rfl fun _ => (zero_div _).le,
    aux_mem_lem_518 zero_le_one (coeff_mem_lem_33 1 l).2 (coeff_mem_lem_33 (fun l => (w l : ℝ)) l).2⟩

theorem coeff_mem_of_witt_lem_9 (hs : AuxNs4823) (hp : p ≠ 2) {z : WittVector p (AuxNs1114 p 2 ι)}
    (h₀ : z.coeff 0 ∈ submoduleDef_104 p w g m o 1 E V) (h₁ : z.coeff 1 ∈ submoduleCoeffISupDef p w g m o 1 E fun _ => 0) (k : ℕ) :
    (z ^ k).coeff 1 ∈ submoduleCoeffISupDef p w g m o k (k * E) fun v => k * V v - V v := by
  cases k with
  | zero =>
    rw [pow_zero, WittVector.one_coeff_eq_of_pos _ _ _ one_pos]
    exact zero_mem _
  | succ k =>
    rw [coeff_eq_lem_3 hs hp, mul_assoc, ← nsmul_eq_mul (k + 1) ((z.coeff 0 ^ p) ^ k * z.coeff 1)]
    refine nsmul_mem (aux_lem_21687 (aux_mem_lem_2682 (aux_mem_lem_2051 (aux_sym_5596 h₀) k) h₁) ?_ ?_ fun v => ?_) _ <;> push_cast <;> linarith

end aux_sym_5167.Flat.AuxNs21.AuxNs1782

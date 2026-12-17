import Proofs.Matrix.MatrixDetLinearMap18

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.aux_sym_10278.aux_sym_7733
open Matrix Complex Filter Topology Metric aux_sym_6671.L aux_sym_6671.aux_sym_10665.Y aux_sym_6671.Z.aux_sym_4567
open aux_sym_6671.N (AuxNs120 complexDef_122)
open aux_sym_6671.N.MatrixDetNs5 (aux_sym_5904 aux_sym_9621 subalgebraComplexAnalyticDef_2 aux_sym_2164 aux_lem_273 complex_analytic_iff_lem_4)
open aux_sym_6671.aux_sym_10665 (aux_sym_364 auxDef_10560 aux_sym_120 aux_decl_156)
open aux_sym_6671.aux_sym_10665.P (aux_sym_4150 aux_eq_lem_10405)
open aux_sym_6671.aux_sym_298 (AuxStruct68)
variable {D : AuxStruct54} {ψ : aux_sym_3583 D.n ℝ → ℂ} {k : ℕ} {x : aux_sym_3583 D.n ℝ} {Z Z' n : aux_sym_3583 D.n ℂ} {P c S : ℝ} {𝒲 : Submodule ℂ (aux_sym_3583 D.n ℂ)}

variable (ψ k x Z) in
def val : ℂ := ψ (aux_sym_489 x (D.e2 Z)) / D.aux_sym_9256 (D.e2 Z) x ^ k
variable (x Z) in
def AuxNs149 : Prop := ∃ y, complexDef_122 D (D.e2 Z) x y
variable (𝒲) in
def Ab : Prop := ∀ Z ∈ 𝒲, ∀ Z' ∈ 𝒲, ad D.L ℂ Z * ad D.L ℂ Z' = ad D.L ℂ Z' * ad D.L ℂ Z ∧
  ∀ Z'' ∈ 𝒲, ad D.L ℂ Z * ad D.L ℂ Z' * ad D.L ℂ Z'' = 0
theorem Ab.aux_decl_416 (h : Ab 𝒲) (m : Z ∈ 𝒲) : AuxNs120 D (D.e2 Z) := (aux_lem_11768 D).1 _ ((pow_three' _).trans ((h Z m Z m).2 Z m))
theorem Ab.add (h : Ab 𝒲) (m : Z ∈ 𝒲) (m' : Z' ∈ 𝒲) : D.e2 (Z + Z') = D.e2 Z * D.e2 Z' := by
  have h1 := (h Z m Z m).2 Z' m'
  have h2 := (h Z m Z' m').2 Z' m'
  have h3 := (h Z' m' Z m).1
  rw [AuxStruct54.e2, AuxStruct54.e2, AuxStruct54.e2, aux_sym_5935]
  generalize ad D.L ℂ Z = A at h1 h2 h3 ⊢
  generalize ad D.L ℂ Z' = B at h1 h2 h3 ⊢
  simp only [sq, mul_add, add_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, ← mul_assoc, h1, h2, h3, zero_mul, smul_zero]
  module
theorem aux_sym_3139 (hx : x ∈ D.X) : AuxNs149 x 0 := ⟨x, by rw [aux_eq_lem_1009]; exact N.MatrixDetNs5.aux_lem_778 hx⟩
variable (ψ k P c n) in
structure AuxNs59 : Prop where
  ok : ∀ x ∈ D.X, ∀ ζ : ℂ, 0 ≤ ζ.im → AuxNs149 x (ζ • n)
  aux_sym_5201 : ∀ x ∈ D.X, ∀ m : ℤ, val ψ k x (((P * m : ℝ) : ℂ) • n) = ψ x
  aux_sym_4537 : ∀ x ∈ D.X, ∀ S, (∀ s : ℝ, ‖val ψ k x ((s : ℂ) • n)‖ ≤ S) → ∀ t : ℝ, 0 ≤ t → ‖val ψ k x ((I * t) • n)‖ ≤ Real.exp (c * t) * S
theorem AuxNs59.mono (d : AuxNs59 ψ k n P c) {c' : ℝ} (l : c ≤ c') : AuxNs59 ψ k n P c' := ⟨d.ok, d.aux_sym_5201, fun x hx S h t t0 =>
  (d.aux_sym_4537 x hx S h t t0).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right l t0))
    ((norm_nonneg _).trans (h 0)))⟩
theorem aux_sym_333 (t : ℝ) : (I * t).im = t := by rw [I_mul_im, ofReal_re]
variable (cn : auxDef_10560)
include cn
theorem aux_sym_7843 (h : Ab 𝒲) (hx : x ∈ D.X) (m : Z ∈ 𝒲) (m' : Z' ∈ 𝒲) (o : AuxNs149 x Z) (o' : AuxNs149 (aux_sym_489 x (D.e2 Z)) Z') :
    AuxNs149 x (Z' + Z) ∧ val ψ k x (Z' + Z) = val ψ k (aux_sym_489 x (D.e2 Z)) Z' / D.aux_sym_9256 (D.e2 Z) x ^ k := by
  have t := (aux_lem_12298 aux_lem_11768 hx (h.aux_decl_416 m) (aux_lem_340 o) (h.aux_decl_416 m')).1 (aux_lem_340 o')
  exact ⟨⟨_, by rw [h.add m' m]; exact t⟩, by rw [val, val, h.add m' m, aux_lem_30529 aux_lem_11768 hx (aux_sym_2164 (h.aux_decl_416 m') (h.aux_decl_416 m)) t,
    ((cn D).1 _ (h.aux_decl_416 m) x hx _ (aux_lem_340 o)).2.1, mul_pow, div_div]⟩
theorem aux_sym_4255 {γ : aux_sym_5527 D.n} (g : auxDef_4889 D.L D.y₀ γ) (l : ∀ y ∈ D.X, ψ (aux_sym_47 γ y) = D.aux_sym_9256 (aux_sym_364 D γ) y ^ k * ψ y) (hx : x ∈ D.X)
    (aux_sym_7132 : AuxNs120 D (D.e2 Z)) (o : AuxNs149 x Z) : AuxNs149 (aux_sym_47 γ x) (aux_sym_364 D γ *ᵥ Z) ∧
      val ψ k (aux_sym_47 γ x) (aux_sym_364 D γ *ᵥ Z) = val ψ k x Z * D.aux_sym_9256 (aux_sym_364 D γ) x ^ k := by
  have aux_sym_1524 := aux_lem_11768
  have a := aux_eq_lem_10405 g
  have e0 := eq_of_complex_lem_560 a.1 (mul_nonsing_inv _ a.1.1) Z
  have aG : AuxNs120 D (D.e2 (aux_sym_364 D γ *ᵥ Z)) := by rw [e0]; exact aux_sym_2164 a.1 (aux_sym_2164 aux_sym_7132 (aux_lem_273 a.1 (mul_nonsing_inv _ a.1.1)))
  have e1 : D.e2 (aux_sym_364 D γ *ᵥ Z) * aux_sym_364 D γ = aux_sym_364 D γ * D.e2 Z := by rw [e0, mul_assoc, mul_assoc, nonsing_inv_mul _ a.1.1, mul_one]
  have t := aux_lem_340 o
  have s := a.2.2 x hx
  have t2 := (aux_lem_12298 aux_sym_1524 hx a.1 s aG).2 (by rw [e1]; exact (aux_lem_12298 aux_sym_1524 hx aux_sym_7132 t a.1).1 (a.2.2 _ t.1) :
    complexDef_122 D _ x (aux_sym_47 γ (aux_sym_489 x (D.e2 Z))))
  have aux_sym_4350 := (cn D).1 _ aux_sym_7132 x hx _ t
  have e := congrArg (· ^ k) ((((cn D).1 _ a.1 x hx _ s).2.1 _).symm.trans ((congrArg (D.aux_sym_9256 · x) e1).trans (aux_sym_4350.2.1 _)))
  simp only [mul_pow] at e
  refine ⟨⟨_, t2⟩, ?_⟩
  rw [val, val, aux_lem_30529 aux_sym_1524 s.1 aG t2, l _ t.1, div_mul_eq_mul_div, div_eq_div_iff (pow_ne_zero _ ((cn D).1 _ aG _ s.1 _ t2).1)
    (pow_ne_zero _ aux_sym_4350.1)]
  linear_combination (-ψ (aux_sym_489 x (D.e2 Z))) * e
theorem AuxNs59.conj (d : AuxNs59 ψ k n P c) (h : Ab 𝒲) (m : n ∈ 𝒲) {γ : aux_sym_5527 D.n} (g : auxDef_4889 D.L D.y₀ γ)
    (l : ∀ y ∈ D.X, ψ (aux_sym_47 γ y) = D.aux_sym_9256 (aux_sym_364 D γ) y ^ k * ψ y) : AuxNs59 ψ k (aux_sym_364 D γ *ᵥ n) P c := by
  have q := fun x hx (ζ : ℂ) z => aux_sym_4255 cn g l hx (h.aux_decl_416 (𝒲.smul_mem ζ m)) (d.ok x hx ζ z)
  simp only [mulVec_smul] at q
  refine ⟨fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩ <;> obtain ⟨x, hx, rfl⟩ := g.2.ge hy
  · exact fun ζ z => (q x hx ζ z).1
  · exact fun m => by rw [(q x hx _ (ofReal_im _).ge).2, d.aux_sym_5201 x hx, l x hx, mul_comm]
  intro S b t t0
  have j := norm_pos_iff.2 (pow_ne_zero k ((cn D).1 _ (aux_eq_lem_10405 g).1 x hx _ ((aux_eq_lem_10405 g).2.2 x hx)).1)
  rw [(q x hx _ (t0.trans_eq (aux_sym_333 t).symm)).2, norm_mul, ← le_div_iff₀ j, mul_div_assoc]
  exact d.aux_sym_4537 x hx _ (fun s => (le_div_iff₀ j).2 (by rw [← norm_mul, ← (q x hx _ (ofReal_im _).ge).2]; exact b s)) t t0
theorem complex_analytic_of_norm_lem_3 (hψ : D.aux_sym_8435 ψ) (c : AuxStruct68 D) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {F : E → aux_sym_3583 D.n ℂ}
    {p : E} (aux_sym_5420 : AnalyticAt ℂ F p) (ga : ∀ q, AuxNs120 D (D.e2 (F q))) {v : Fin c.N → ℂ} (aux_sym_6589 : v ∈ c.Ω) (o : AuxNs149 (c.pt v) (F p)) :
    AnalyticAt ℂ (fun q : E × (Fin c.N → ℂ) => val ψ k (c.pt q.2) (F q.1)) (p, v) := by
  have aux_sym_1524 := aux_lem_11768
  have aux_sym_2072 : ∀ u, AuxNs120 D (D.e2 (c.B *ᵥ u)) := fun u => (aux_sym_1524 D).1 _ (((aux_sym_1524 D).2.2 _ aux_sym_4150).2.1 _ (by rw [mulVec_mulVec, c.op.2.2.2.2]))
  have aux_sym_3262 : ∀ q : E × (Fin c.N → ℂ), q.2 ∈ c.Ω → ∀ y, complexDef_122 D (D.e2 (F q.1)) (c.pt q.2) y ↔
      complexDef_122 D (D.e2 (F q.1) * D.e2 (c.B *ᵥ q.2)) D.y₀ y := fun q hu y => by
    have tr := (((aux_lem_6194 D).1 _ aux_sym_4150).2 _ (c.bij.1 _ hu).1).2.1
    rw [aux_sym_298.aux_sym_3719.aux_lem_31147 c hu] at tr
    exact aux_lem_12298 aux_sym_1524 aux_sym_4150 (aux_sym_2072 _) tr (ga _)
  have aG : aux_sym_5904 (subalgebraComplexAnalyticDef_2 (p, v)) fun q : E × (Fin c.N → ℂ) => D.e2 (F q.1) * D.e2 (c.B *ᵥ q.2) :=
    (aux_sym_9621.e2 (complex_analytic_iff_lem_4.2 (AnalyticAt.comp (f := Prod.fst) (x := (p, v)) aux_sym_5420 analyticAt_fst))).mul
      (aux_sym_9621.e2 (complex_analytic_iff_lem_4.2 (AnalyticAt.comp (f := Prod.snd) (x := (p, v)) (aux_sym_298.MvpolyMatrixNs34.aux_sym_378 c.B.mulVecLin v) analyticAt_snd)))
  have t := (aux_sym_3262 (p, v) aux_sym_6589 _).1 (aux_lem_340 o)
  obtain ⟨m1, -, aux_sym_1112⟩ := aux_sym_8472 aux_sym_1524 aux_sym_6407 aux_sym_4150 aG (fun q => aux_sym_2164 (ga _) (aux_sym_2072 _)) t
  refine ((complex_analytic_of_eventually_lem_3 hψ (m1.mono fun q h => h.1) aux_sym_1112).div (AnalyticAt.pow (mem_of_subalgebra_complex_lem_2 aG D.y₀) k)
    (pow_ne_zero _ ((cn D).1 _ (aux_sym_2164 (ga _) (aux_sym_2072 _)) _ aux_sym_4150 _ t).1)).congr ?_
  filter_upwards [m1, (continuous_snd.tendsto (p, v)).eventually (c.op.1.eventually_mem aux_sym_6589)] with q a b
  rw [val, aux_lem_30529 aux_sym_1524 (c.bij.1 _ b).1 (ga _) ((aux_sym_3262 q b _).2 a), eq_of_complex_lem_1033 _ (c.pt q.2), aux_sym_298.aux_sym_3719.aux_lem_31147 c b]
  rfl

end aux_sym_6671.aux_sym_10278.aux_sym_7733

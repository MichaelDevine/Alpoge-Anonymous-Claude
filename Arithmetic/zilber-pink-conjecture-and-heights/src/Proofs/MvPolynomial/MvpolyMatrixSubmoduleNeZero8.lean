import Proofs.MvPolynomial.MvpolyPolyMatrix225
import Proofs.MvPolynomial.MvpolyMatrixLinearMap27
import Proofs.MvPolynomial.MvpolyMatrixDetLt3

set_option autoImplicit false
noncomputable section
namespace AuxNs1671.Sc
open Matrix Complex aux_sym_6671 aux_sym_6671.L AuxNs1671.AuxNs30 AuxNs1671.aux_sym_1764 Set Filter Topology AuxNs6218
open aux_sym_2832 (co)
open aux_sym_2832.aux_sym_5475 (complexFinsetProdDef_5 aux_sym_8103)
theorem prod_ne_zero_of_complex_finset_lem_2 {A κ : Type} {θ : A → κ → ℂ} (c₀ : κ) (𝒰 : Finset κ) {T T' : A} (h : aux_sym_9078.aux_sym_5591 (θ T) (θ T')) :
    (∏ k ∈ 𝒰, θ T k ≠ 0 → ∏ k ∈ 𝒰, θ T' k ≠ 0) ∧ aux_sym_8103 θ c₀ 𝒰 T' = aux_sym_8103 θ c₀ 𝒰 T := by
  obtain ⟨s, s0, e⟩ := h
  have p : ∏ k ∈ 𝒰, θ T' k = s ^ 𝒰.card * ∏ k ∈ 𝒰, θ T k := by simp [e, Finset.prod_mul_distrib]
  refine ⟨fun u => p ▸ mul_ne_zero (pow_ne_zero _ s0) u, funext (Option.rec ?_ fun k => ?_)⟩
  · show θ T' c₀ ^ _ / _ = θ T c₀ ^ _ / _
    rw [p, e, Pi.smul_apply, smul_eq_mul, mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ s0)]
  · show θ T' k / θ T' c₀ = θ T k / θ T c₀
    rw [e]; exact mul_div_mul_left _ _ s0
variable {n g r : ℕ} {B : AuxNs6218 g} {D : aux_sym_2482 n} {μ₀ : aux_sym_3583 n ℂ} {𝔲 : aux_sym_2832.Sub r} {A : Set (aux_sym_3583 n ℂ)}
theorem of_complex_lem_248 {Γ k χ} {f : aux_sym_2504 D μ₀ → ℂ} (h : AuxNs2025 D.aux_decl_417 μ₀ Γ k χ f) : AuxNs2025 D μ₀ Γ k χ f := ⟨h.1, h.2, h.3, h.4, h.5⟩
theorem aux_sym_822 (aux_sym_1524 : auxDef_11238) (fx : auxDef_13417) (h₀ : μ₀ ∈ aux_sym_8060 D) (e : AuxNs79 D μ₀ r B 𝔲) : AuxStruct232 D μ₀ :=
  ⟨(aux_sym_1524 n D μ₀ h₀).1, fun μ m => ((aux_sym_1524 n D μ₀ h₀).2.1 μ m).1, fun μ m => (fx n D μ₀ h₀ g r B 𝔲 e μ m).2.elim fun _ u => ⟨_, u.1⟩,
    fun μ F F' u => (fx n D μ₀ h₀ g r B 𝔲 e μ u.1).1 F F' u⟩
variable (a : AuxStruct182) (y : AuxStruct44) (aux_sym_10669 : aux_sym_924) (d : auxDef_4049) (t : auxDef_6380) (lc : compactDef_2) (aux_sym_10135 : finrankSubfieldComplexDef) (al : auxDef_11638) (aux_sym_1524 : auxDef_11238) (gp : auxDef_14198)
  (aux_sym_9054 : auxDef_4243) (fx : auxDef_13417) (im : linearMapComplexNormDef)
include a y aux_sym_10669 d t lc aux_sym_10135 al aux_sym_1524 gp aux_sym_9054 fx im
theorem aux_sym_8905 (h₀ : μ₀ ∈ aux_sym_8060 D) (e : AuxNs79 D μ₀ r B 𝔲) {l x} (aux_sym_10648 : aux_sym_5787 l x) (s : A ⊆ aux_sym_94 D μ₀) (eA : aux_sym_179 l x = e.σ '' A) :
    ∃ (Γ : _) (G : aux_sym_298.AuxStruct92) (ν : aux_sym_298.complexDef_360 G → _), aux_sym_7290 D μ₀ Γ A (aux_sym_5734 D μ₀) ν := by
  obtain ⟨M₀, M0, h⟩ := aux_sym_2832.AuxNs1460.aux_decl_400 (aux_sym_2832.AuxNs1460.aux_decl_400 (a.b.fld_134 g) (gp n D μ₀ h₀ g r B 𝔲 e))
    (aux_sym_2832.AuxNs1460.aux_decl_400 (aux_sym_10135 g) (aux_sym_2832.AuxNs1460.aux_decl_400 (a.b.fld_2600 g) (aux_sym_1285 a d aux_sym_10135 al g)))
  obtain ⟨M, M0, aux_sym_7414, aux_sym_9823⟩ : ∃ M, 0 < M ∧ 3 ∣ M ∧ M₀ ∣ M := ⟨3 * M₀, by omega, dvd_mul_right _ _, dvd_mul_left _ _⟩
  obtain ⟨⟨⟨c, h_step_4764, aux_sym_1573⟩, Γ, gp⟩, aux_sym_10135, mu, a0⟩ := h M M0 aux_sym_9823
  obtain ⟨𝒟⟩ := mu r 𝔲 e.aux_sym_4960.1
  obtain ⟨κ, θ, h_step_6179, b⟩ := y.base B.D M M0 aux_sym_7414
  have aux_sym_9404 := a.b.aux_sym_9596 g r M c h_step_4764 aux_sym_1573
  obtain ⟨⟨𝒯, aux_sym_5355⟩, -⟩ := aux_sym_10135 r 𝔲 𝒟 aux_sym_7414 B _ θ h_step_6179 b
  obtain ⟨G, Φ, π, aux_sym_7426⟩ := aux_sym_3431 a y d t lc aux_sym_10669.aux_sym_4350 M0 aux_sym_7414 aux_sym_10648
  have aux_sym_8367 := (a0 r 𝔲 𝒟 aux_sym_7414 B _ θ h_step_6179 b _ _ aux_sym_10648).1
  rw [eA] at aux_sym_7426 aux_sym_8367
  obtain ⟨ι, i⟩ : ∃ ι : B.P r → aux_sym_3583 n ℂ, ∀ μ ∈ aux_sym_94 D μ₀, ι (e.σ μ) = μ :=
    let ⟨l, _, i⟩ := im n D μ₀ h₀ g r B 𝔲 e; ⟨fun z => l (aux_sym_2832.aux_sym_8744 z.1, aux_sym_135 z.2), fun μ m => (i μ m).1.symm⟩
  have X : ∀ μ ∈ aux_sym_94 D μ₀, e.σ μ ∈ B.X r := fun μ m => ((e.pt μ _).1 ⟨m, rfl⟩).1
  have n1 : ∀ v ∈ G.X, ι (Φ v) ∈ A ∧ e.σ (ι (Φ v)) = Φ v := fun v m => by
    obtain ⟨μ, u, w⟩ := aux_sym_7426.im.1.le ⟨v, m, rfl⟩
    rw [← w, i μ (s u)]; exact ⟨u, rfl⟩
  have aux_sym_9003 := fun μ m μ' m' => (gp.2.2 μ m μ' m').1.trans aux_iff_lem_928
  have c1 : ∀ M k, (fun μ => co M (e.σ μ).1 k) ∈ aux_sym_5734 D μ₀ := fun M k =>
    let ⟨_, f, u, v⟩ := aux_sym_2591.aux_eq_lem_7402 aux_sym_1524 h₀ e a y M k; ⟨f, aux_mem_lem_992 u, v⟩
  have c2 : ∀ φ ∈ B.D.aux_sym_4913, (fun μ => φ (e.σ μ).2) ∈ aux_sym_5734 D μ₀ := fun φ h =>
    let ⟨f, u, v⟩ := aux_sym_2591.aux_eq_lem_5831 aux_sym_1524 h₀ e a y h; ⟨f, aux_mem_lem_992 u, v⟩
  have aux_sym_10146 : ∀ k, (fun μ => aux_sym_2838 (co M) θ (e.σ μ) k) ∈ aux_sym_5734 D μ₀ := fun k => mul_mem (c1 M k.1) (c2 _ (b.aux_sym_5811 k.2))
  refine ⟨Γ, G, fun v => ι (Φ v), gp.1, ⟨aux_sym_7426.aux_sym_680, Subset.antisymm (image_subset_iff.2 fun v m => (n1 v m).1) fun p u =>
    let ⟨v, m, w⟩ := aux_sym_7426.im.1.ge ⟨p, u, rfl⟩; ⟨v, m, (congrArg ι w).trans (i p (s u))⟩, s⟩, fun F u v m => ?_, fun q m u => ?_, fun p u => ?_⟩
  · obtain ⟨L, f1, f2⟩ := (fx n D μ₀ h₀ g r B 𝔲 e _ (s (n1 v m).1)).2
    have aux_sym_5420 : AnalyticAt ℂ (fun w i j => MvPolynomial.eval (aux_decl_368 (Φ w)) (L i j)) v := analyticAt_pi_iff.2 fun _ =>
      analyticAt_pi_iff.2 fun _ => aux_sym_2832.aux_sym_5475.P.complex_analytic_of_mvpoly_lem_9 (aux_sym_7426.aux_sym_5420 v m).1 _
    rw [(n1 v m).2] at f1
    refine complex_analytic_of_eventually_lem_2 u aux_sym_5420 (((G.op.eventually_mem m).and (eventually_nhds_eq_of_complex_lem_16 aux_sym_5420.continuousAt f1.2.2)).mono fun w z => ⟨s (n1 w z.1).1, ?_, z.2⟩)
    have := f2 _ (s (n1 w z.1).1)
    rw [(n1 w z.1).2] at this
    exact this
  · obtain ⟨_, ⟨k, P, -, -, rfl⟩, f2, aux_sym_2616⟩ := (AuxNs383.aux_sym_5238.aux_sym_9434.1 aux_sym_8367.1).2 _ (X q m) fun ⟨β, u1, δ, aux_sym_8753, _, ⟨p, w, rfl⟩, z⟩ =>
      let ⟨γ, v, z⟩ := (aux_sym_9003 p (s w) q m).1 ⟨β, u1, δ, aux_sym_8753, _, rfl, z⟩; u ⟨γ, v, p, w, z⟩
    exact ⟨_, aux_sym_911 aux_sym_10146 P, f2, fun p' ⟨γ, v, p, w, z⟩ => aux_sym_2616 _ (aux_subset_lem_64 (singleton_subset_iff.2 (mem_image_of_mem _ w))
      ((aux_sym_9003 p (s w) p' (z ▸ complex_mem_lem_17 gp.1 v (s w))).2 ⟨γ, v, z⟩))⟩
  obtain ⟨c₀, 𝒰, c0, aux_sym_6979, un⟩ := aux_sym_4795 a y aux_sym_10669 M0 aux_sym_1573 b aux_sym_5355 (X p (s u))
  obtain ⟨U, o⟩ := un _ G Φ π aux_sym_7426 aux_sym_8367
  have aux_sym_10046 : (fun μ => ∏ k ∈ 𝒰, aux_sym_2838 (co M) θ (e.σ μ) k) ∈ aux_sym_5734 D μ₀ := by
    have := prod_mem (S := aux_sym_5734 D μ₀) fun k (_ : k ∈ 𝒰) => aux_sym_10146 k
    rwa [Finset.prod_fn] at this
  obtain ⟨O, aux_sym_2833⟩ : ∃ O, O = {μ ∈ aux_sym_94 D μ₀ | ∏ k ∈ 𝒰, aux_sym_2838 (co M) θ (e.σ μ) k ≠ 0} := ⟨_, rfl⟩
  have aux_sym_4544 : ∀ μ ∈ O, aux_sym_2838 (co M) θ (e.σ μ) c₀ ≠ 0 := fun μ m => Finset.prod_ne_zero_iff.1 (aux_sym_2833.le m).2 _ c0
  have aux_sym_6544 := fun v (m : v ∈ U.Ω) => n1 v (o.om.le m).1
  refine ⟨_, _, U, O, fun μ => aux_sym_8103 (aux_sym_2838 (co M) θ) c₀ 𝒰 (e.σ μ), aux_sym_2833.ge ⟨s u, aux_sym_6979.2⟩, ⟨_, aux_sym_10046, aux_sym_2833⟩, ⟨o.aux_sym_1794, o.conn, o.om.trans
    (Set.ext fun v => and_congr_right fun m => ?_)⟩, ⟨fun v m => by rw [o.x, (aux_sym_6544 v m).2], Option.rec (mem_of_complex_lem_168 (mul_mem (aux_mem_lem_2549 (pow_mem (aux_sym_10146 c₀) 𝒰.card))
      (aux_mem_lem_173 aux_sym_10046 fun μ m => (aux_sym_2833.le m).2)) fun _ _ => div_eq_mul_inv _ _) fun k => mem_of_complex_lem_168 (mul_mem (aux_mem_lem_2549 (aux_sym_10146 k)) (aux_mem_lem_173 (aux_sym_10146 c₀) aux_sym_4544))
        fun _ _ => div_eq_mul_inv _ _⟩, fun γ v μ m => ?_, fun v m v' m' z => (aux_sym_9003 _ (s (aux_sym_6544 v m).1) _ (s (aux_sym_6544 v' m').1)).1 ?_,
          fun Λ le F ⟨k, S, f, f1, f2⟩ => ?_⟩
  · rw [aux_sym_2833, mem_preimage, mem_preimage, mem_sep_iff, (n1 v m).2]
    exact and_congr_left' (iff_of_true ((n1 v m).2 ▸ X _ (s (n1 v m).1)) (s (n1 v m).1))
  · have m' := complex_mem_lem_17 gp.1 v (aux_sym_2833.le m).1
    have := prod_ne_zero_of_complex_finset_lem_2 c₀ 𝒰 (aux_lem_12755 y aux_sym_9404 b (X μ (aux_sym_2833.le m).1) ((aux_sym_9003 μ (aux_sym_2833.le m).1 _ m').2 ⟨γ, v, rfl⟩)).1
    exact ⟨aux_sym_2833.ge ⟨m', this.1 (aux_sym_2833.le m).2⟩, this.2⟩
  · rw [(aux_sym_6544 v m).2, (aux_sym_6544 v' m').2]; exact o.sep v m v' m' z
  have aux_sym_822 := aux_sym_822 aux_sym_1524 fx h₀ e
  have aux_sym_2616 := fun χ m => of_complex_lem_248 (D := D) (f1 χ m).1
  obtain ⟨φ, g1, ⟨q, N, i, j, σ, d1, d2⟩, g2, aux_sym_8244⟩ := aux_decl_26 a aux_sym_1524 aux_sym_9054 fx im h₀ e gp le y.lv aux_sym_9404 b aux_sym_2616 c₀
  obtain ⟨ψ, p1, p2⟩ := aux_sym_18 aux_sym_822 (σ := σ) (q := q) d1 (fun μ F z => (d2 μ F z).1) aux_sym_2616
  refine ⟨fun μ => φ (e.σ μ), mem_of_complex_lem_168 (mul_mem (pow_mem (aux_mem_lem_2549 p1) N) (mul_mem
    (pow_mem (aux_mem_lem_173 (c1 M c₀.1) fun μ m => left_ne_zero_of_mul (aux_sym_4544 μ m)) i)
    (pow_mem (aux_mem_lem_173 (c2 _ (b.aux_sym_5811 c₀.2)) fun μ m => right_ne_zero_of_mul (aux_sym_4544 μ m)) j))) fun μ m => ?_, fun μ m => ?_, g2, fun β xl => ?_⟩
  · obtain ⟨F, z⟩ := aux_sym_822.ex μ (aux_sym_2833.le m).1
    exact (d2 μ F z).2.trans (congrArg₂ (· * ·) (congrArg (· ^ N) (p2 μ F z).symm) rfl)
  · obtain ⟨F, z⟩ := aux_sym_822.ex μ (aux_sym_2833.le m).1
    exact (g1 μ F z (aux_sym_4544 μ m)).trans (f2 μ F z).symm
  · obtain ⟨C, h⟩ := (aux_sym_8244 _ G Φ π 𝒰 U (image_mono s) aux_sym_7426 c0 o).2 β xl
    exact ⟨C, fun u u1 aux_sym_8753 => (congrArg (fun z => ‖φ z‖) (aux_sym_6544 _ (xl.2.1 (show 0 < u.im from one_pos.trans_le aux_sym_8753))).2).trans_le (h u u1 aux_sym_8753)⟩
theorem aux_lem_10767 (aux_sym_6886 : auxDef_8653) (h₀ : μ₀ ∈ aux_sym_8060 D) (e : AuxNs79 D μ₀ r B 𝔲) {l x} (aux_sym_10648 : aux_sym_5787 l x) (s : A ⊆ aux_sym_94 D μ₀) (eA : aux_sym_179 l x = e.σ '' A)
    (ne : A.Nonempty) (us : aux_sym_744 D A) {Γ} (ar : AuxNs326 D μ₀ Γ) : aux_sym_9078.F.auxDef_14139 (aux_sym_94 D μ₀) (aux_sym_4531 D μ₀ Γ) (aux_sym_2832.aux_decl_443 (Eqv D Γ) A) :=
  let ⟨_, _, _, k⟩ := aux_sym_8905 a y aux_sym_10669 d t lc aux_sym_10135 al aux_sym_1524 gp aux_sym_9054 fx im h₀ e aux_sym_10648 s eA
  let ⟨q, σ, q0, d1, d2⟩ := aux_sym_9054 n D μ₀ h₀ g r B 𝔲 e
  gen (aux_sym_822 aux_sym_1524 fx h₀ e) (aux_sym_298.P.aux_sym_3407 a.G.f.fld_1734) aux_sym_6886 h₀ k aux_sym_1524 (σ := σ) (q := q) q0 d1 (fun μ F z => (d2 μ F z).1) ne us ar
theorem aux_lem_27839 (aux_sym_6886 : auxDef_8653) (em : auxDef_6233) (aux_sym_3558 : AuxNs3028) : auxDef_14252 := by
  rintro n D μ₀ h₀ Γ _ ar ⟨U, u1, aux_sym_8753, ⟨μ, m⟩, rfl⟩
  obtain ⟨g, r, B, 𝔲, ⟨e⟩⟩ := em n D μ₀ h₀
  obtain ⟨ad, -, aux_sym_8790⟩ := (aux_sym_3558 n D μ₀ h₀ g r B 𝔲 e).2.2.1 U u1 μ m
  exact aux_lem_10767 a y aux_sym_10669 d t lc aux_sym_10135 al aux_sym_1524 gp aux_sym_9054 fx im aux_sym_6886 h₀ e ⟨ad.1.aux_sym_9307 a.l, aux_lem_4423 ad.2⟩ (fun _ u => u.1) aux_sym_8790 ⟨μ, m⟩
    (fun s u p v => ⟨((aux_sym_1524 n D μ₀ h₀).2.1 p v.1).1 s (complex_mem_lem_27 u), by
      rw [aux_lem_26485 v.1 (complex_mem_lem_27 u)]; exact add_mem v.2 (Submodule.span_mono (image_mono aux_sym_8753) u)⟩) ar
end AuxNs1671.Sc

module
public import Proofs.WittVector.WittNumberFieldPlaceDefs

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs391
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField Module aux_sym_4157 aux_sym_5167.V.aux_sym_7037
    aux_sym_5167.V.aux_sym_7037.AuxNs207 aux_sym_5167.V.AuxNs272
open aux_sym_5167.aux_sym_10678.Core (AuxNs400)
open aux_sym_5167.aux_sym_10678.AuxNs243 (AuxNs536)
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

private theorem aux_mem_lem_1404 {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type}
    [CommRing K] (ω : ι → ℝ) : (1 : AuxStruct4 K dep) ∈ submoduleDef_45 p dep K ω 0 := by
  classical
  rw [aux_sym_6919]
  intro a ha
  rw [show (1 : AuxStruct4 K dep) = monomial 0 1 from rfl] at ha
  have h0 : a = 0 := Finset.mem_singleton.1 (support_monomial_subset ha)
  rw [h0, aux_sym_377, map_zero]

private theorem aux_sym_6652 {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
    {ω : ι → ℝ} {x y : ℝ} {Q : AuxStruct4 K dep} (hQ : Q ∈ submoduleDef_45 p dep K ω x) (h : x ≤ y) :
    Q ∈ submoduleDef_45 p dep K ω y :=
  aux_sym_6919.2 fun b hb => (aux_sym_6919.1 hQ b hb).trans h

private theorem aux_mem_lem_2330 {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
    [Nontrivial K] (v : aux_sym_384 dep) :
    (X v : AuxStruct4 K dep) ∈ submoduleDef_45 p dep K 1 (aux_sym_3308 p v) := by
  classical
  rw [aux_sym_6919]
  intro a ha
  rw [MvPolynomial.support_X, Finset.mem_singleton] at ha
  subst ha
  simp [aux_sym_377, Finsupp.weight_apply, Finsupp.sum_single_index]

private theorem sum_prod_mem_of_finset_lem_17 {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type}
    [CommRing K] {α : Type} (s : Finset α) (f : α → AuxStruct4 K dep) (g : α → ℝ) (e : α → ℕ)
    (hf : ∀ w ∈ s, f w ∈ submoduleDef_45 p dep K 1 (g w)) :
    ∏ w ∈ s, f w ^ e w ∈ submoduleDef_45 p dep K 1 (∑ w ∈ s, (e w : ℝ) * g w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aux_mem_lem_1404 (p := p) (dep := dep) (K := K) 1
  | insert w s hw ih =>
    rw [Finset.prod_insert hw, Finset.sum_insert hw]
    exact aux_sym_3570 (aux_mem_lem_1507 (hf w (Finset.mem_insert_self _ _)) _)
      (ih fun w' hw' => hf w' (Finset.mem_insert_of_mem hw'))

private theorem mem_of_prime_lem_43 {p : ℕ} [Fact p.Prime] {ι κ : Type} {dep : ι → ℕ} {h_step_5712 : κ → ℕ}
    {K : Type} [CommRing K] (φ : aux_sym_384 dep → AuxStruct4 K h_step_5712) (hφ : ∀ w, φ w ∈ submoduleDef_45 p h_step_5712 K 1 (aux_sym_3308 p w))
    {γ : ℝ} {R : AuxStruct4 K dep} (hR : R ∈ submoduleDef_45 p dep K 1 γ) : bind₁ φ R ∈ submoduleDef_45 p h_step_5712 K 1 γ := by
  classical
  rw [R.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [bind₁_monomial, ← smul_eq_C_mul]
  refine Submodule.smul_mem _ _ (aux_sym_6652 (sum_prod_mem_of_finset_lem_17 _ _ _ _ fun w _ => hφ w) ?_)
  refine le_of_eq_of_le ?_ (aux_sym_6919.1 hR a ha)
  simp [aux_sym_377, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]

private theorem aux_lem_6943 {p : ℕ} {ι : Type} {dep : ι → ℕ} {K S : Type} [CommRing K] [CommRing S]
    [Algebra K S] (z : aux_sym_3628 p ι S) (c : K) : ev K dep z (C c) = algebraMap K S c := by
  change aeval _ (C c) = _
  exact aeval_C _ _

private theorem eq_of_prime_lem_79 {p n : ℕ} [Fact p.Prime] (hn : 0 < n) :
    ((p ^ (n - 1) : ℕ) : ℝ) * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n) = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel, Nat.cast_pow, zero_add, pow_one]
  rw [← mul_div_assoc, div_eq_one_iff_eq (pow_ne_zero _ hp)]
  ring

private theorem sum_le_of_mvpoly_lem {Φ K : Type} [Fintype Φ] [CommRing K] {G : MvPolynomial Φ K}
    {d : ℕ} (hG : G.totalDegree ≤ d) {α : Φ →₀ ℕ} (hα : α ∈ G.support) : ∑ l, α l ≤ d := by
  have h := le_totalDegree hα
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
  exact h.trans hG

private def aux_sym_271 {ι : Type} {n : ℕ} (i : ι) (j : ℕ) (h : j < n) : aux_sym_384 fun _ : ι => n := ⟨(i, j), h⟩

section AuxNs1244
variable {p n : ℕ} [Fact p.Prime] (hn : 0 < n)

private theorem aux_mem_lem_1831 {ι K : Type} [CommRing K] [Nontrivial K] (i : ι) :
    (X (aux_sym_271 i 0 hn) : AuxStruct4 K fun _ : ι => n) ∈
      submoduleDef_45 p (fun _ : ι => n) K 1 ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n) := by
  have e : aux_sym_3308 p (aux_sym_271 i 0 hn) = (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n := by simp only [aux_sym_3308, aux_sym_271]
  rw [← e]
  exact aux_mem_lem_2330 _

omit [Fact p.Prime] in
private theorem coeff_eq_lem_129 {ι K S : Type} [CommRing K] [CommRing S] [Algebra K S]
    (z : aux_sym_3628 p ι S) (i : ι) :
    ev K (fun _ : ι => n) z (X (aux_sym_271 i 0 hn)) = (z i).coeff 0 := by
  rw [aux_lem_23598]
  rfl

private def aux_decl_236 {κ : Type} [Fintype κ] {K : Type} [CommRing K] (G : MvPolynomial κ K) :
    AuxStruct4 K fun _ : κ => n :=
  ∑ α ∈ G.support, C (G.coeff α) * ∏ l, X (aux_sym_271 l 0 hn) ^ α l

omit [Fact p.Prime] in
private theorem coeff_of_mvpoly_lem_26 {κ : Type} [Fintype κ] {K S : Type} [CommRing K] [CommRing S]
    [Algebra K S] (G : MvPolynomial κ K) (z : aux_sym_3628 p κ S) :
    ev K _ z (aux_decl_236 hn G) = aeval (fun l => (z l).coeff 0) G := by
  rw [aeval_def, eval₂_eq']
  simp only [aux_decl_236, map_sum, map_mul, map_prod, map_pow, aux_lem_6943, coeff_eq_lem_129]

private theorem mem_of_mvpoly_lem_68 {κ : Type} [Fintype κ] {K : Type} [CommRing K] [Nontrivial K]
    (G : MvPolynomial κ K) (d : ℕ) (hG : G.totalDegree ≤ d) :
    aux_decl_236 hn G ^ p ^ (n - 1) ∈ submoduleDef_45 p (fun _ : κ => n) K 1 d := by
  have h1 : aux_decl_236 hn G ∈
      submoduleDef_45 p (fun _ : κ => n) K 1 (d * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n)) := by
    refine Submodule.sum_mem _ fun α hα => ?_
    rw [C_mul']
    refine Submodule.smul_mem _ _ (aux_sym_6652 (sum_prod_mem_of_finset_lem_17 Finset.univ
      (fun l => X (aux_sym_271 l 0 hn)) (fun _ => (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n) (fun l => α l)
      fun l _ => aux_mem_lem_1831 hn l) ?_)
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast sum_le_of_mvpoly_lem hG hα) (by positivity)
  refine aux_sym_6652 (aux_mem_lem_1507 h1 (p ^ (n - 1))) (le_of_eq ?_)
  rw [mul_comm (d : ℝ), ← mul_assoc, eq_of_prime_lem_79 hn, one_mul]

private def mvpolyCoeffSumDef_3 {Φ ζ : Type} [Fintype Φ] {K : Type} [CommRing K] (d : ℕ)
    (G : MvPolynomial Φ K) :
    AuxStruct4 K fun _ : ζ ⊕ Option Φ => n :=
  ∑ α ∈ G.support, C (G.coeff α) * (∏ l, X (aux_sym_271 (.inr (some l)) 0 hn) ^ α l) *
    X (aux_sym_271 (.inr none) 0 hn) ^ (d - ∑ l, α l)

omit [Fact p.Prime] in
private theorem alg_hom_coeff_eq_of_mvpoly_lem_6 {Φ ζ : Type} [Fintype Φ] {K S : Type} [CommRing K] [CommRing S]
    [Algebra K S] (d : ℕ) (G : MvPolynomial Φ K) (z : aux_sym_3628 p (ζ ⊕ Option Φ) S) :
    ev K _ z (mvpolyCoeffSumDef_3 (ζ := ζ) hn d G) = ∑ α ∈ G.support, algebraMap K S (G.coeff α) *
      (∏ l, (z (.inr (some l))).coeff 0 ^ α l) * (z (.inr none)).coeff 0 ^ (d - ∑ l, α l) := by
  simp only [mvpolyCoeffSumDef_3, map_sum, map_mul, map_prod, map_pow, aux_lem_6943, coeff_eq_lem_129]

private theorem option_mem_of_mvpoly_lem {Φ ζ : Type} [Fintype Φ] {K : Type} [CommRing K]
    [Nontrivial K] (d : ℕ) (G : MvPolynomial Φ K) (hG : G.totalDegree ≤ d) :
    mvpolyCoeffSumDef_3 (ζ := ζ) hn d G ^ p ^ (n - 1) ∈ submoduleDef_45 p (fun _ : ζ ⊕ Option Φ => n) K 1 d := by
  have h1 : mvpolyCoeffSumDef_3 (ζ := ζ) hn d G ∈
      submoduleDef_45 p (fun _ : ζ ⊕ Option Φ => n) K 1 (d * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n)) := by
    refine Submodule.sum_mem _ fun α hα => ?_
    have hs := sum_le_of_mvpoly_lem hG hα
    have hP := sum_prod_mem_of_finset_lem_17 (p := p) Finset.univ
      (fun l => (X (aux_sym_271 (ι := ζ ⊕ Option Φ) (.inr (some l)) 0 hn) :
        AuxStruct4 K fun _ : ζ ⊕ Option Φ => n))
      (fun _ => (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n) (fun l => α l)
      fun l _ => aux_mem_lem_1831 (p := p) hn _
    have hX := aux_mem_lem_1507 (aux_mem_lem_1831 (p := p) (K := K) (ι := ζ ⊕ Option Φ) hn (.inr none))
      (d - ∑ l, α l)
    have h_step_43411 := aux_sym_3570 hP hX
    rw [mul_assoc, C_mul']
    refine Submodule.smul_mem _ _ (aux_sym_6652 h_step_43411 (le_of_eq ?_))
    have e : ((d - ∑ l, α l : ℕ) : ℝ) = d - ∑ l, (α l : ℝ) := by
      rw [Nat.cast_sub hs]
      push_cast
      ring
    rw [e, ← Finset.sum_mul]
    ring
  refine aux_sym_6652 (aux_mem_lem_1507 h1 (p ^ (n - 1))) (le_of_eq ?_)
  rw [mul_comm (d : ℝ), ← mul_assoc, eq_of_prime_lem_79 hn, one_mul]

end AuxNs1244

private theorem alg_hom_coeff_eq_of_mvpoly_lem_3 {Φ K S : Type} [Fintype Φ] [CommRing K] [CommRing S] [Algebra K S]
    (G : MvPolynomial Φ K) (d : ℕ) (hG : G.totalDegree ≤ d) (x : Φ → S) (a t : S)
    (hat : a * t = 1) :
    a ^ d * ∑ α ∈ G.support,
      algebraMap K S (G.coeff α) * (∏ l, (x l * t) ^ α l) * t ^ (d - ∑ l, α l) = aeval x G := by
  rw [aeval_def, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hs := sum_le_of_mvpoly_lem hG hα
  have ht : t ^ (∑ l, α l) * t ^ (d - ∑ l, α l) = t ^ d := by rw [← pow_add, Nat.add_sub_cancel' hs]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  calc _ = algebraMap K S (G.coeff α) * (∏ l, x l ^ α l) *
        (t ^ (∑ l, α l) * t ^ (d - ∑ l, α l)) * a ^ d := by ring
    _ = _ := by rw [ht, mul_assoc _ (t ^ d), ← mul_pow, mul_comm t a, hat, one_pow, mul_one]

private def optionDef_100 {ζ Φ : Type} {n : ℕ} (K : Type) [CommRing K] (R : AuxStruct4 K fun _ : ζ => n) :
    AuxStruct4 K fun _ : ζ ⊕ Option Φ => n :=
  bind₁ (fun w : aux_sym_384 (fun _ : ζ => n) => X (aux_sym_271 (.inl w.1.1) w.1.2 w.2)) R

private theorem eq_of_option_lem_29 {ζ Φ : Type} {p n : ℕ} {K S : Type} [CommRing K] [CommRing S]
    [Algebra K S] (z : aux_sym_3628 p (ζ ⊕ Option Φ) S) (R : AuxStruct4 K fun _ : ζ => n) :
    ev K _ z (optionDef_100 (Φ := Φ) K R) = ev K _ (fun i => z (.inl i)) R := by
  change aeval _ (bind₁ _ R) = aeval _ R
  rw [aeval_bind₁]
  congr 2
  funext w
  exact aeval_X _ _

private theorem option_mem_of_prime_lem {ζ Φ : Type} {p n : ℕ} [Fact p.Prime] {K : Type} [CommRing K]
    [Nontrivial K] {γ : ℝ} {R : AuxStruct4 K fun _ : ζ => n} (hR : R ∈ submoduleDef_45 p _ K 1 γ) :
    optionDef_100 (Φ := Φ) K R ∈ submoduleDef_45 p (fun _ : ζ ⊕ Option Φ => n) K 1 γ := by
  refine mem_of_prime_lem_43 _ (fun w => ?_) hR
  have e : aux_sym_3308 p (aux_sym_271 (ι := ζ ⊕ Option Φ) (n := n) (.inl w.1.1) w.1.2 w.2) = aux_sym_3308 p w := by
    simp only [aux_sym_3308, aux_sym_271]
  rw [← e]
  exact aux_mem_lem_2330 _

section h_step_36122
variable {Φ η ψ ζ : Type} [Fintype η] (𝒞 : AuxNs471 Φ η ψ ζ)

private def auxDef_2787 {R : Type} [CommRing R] (y : Φ ⊕ η ⊕ η → R) (e : η → ℤ) : R :=
  ∏ j, y (.inr (.inl j)) ^ (e j).toNat * y (.inr (.inr j)) ^ (-e j).toNat

private def auxDef_2989 {R : Type} [CommRing R] (y : Φ ⊕ η ⊕ η → R) (μ : Φ × (η → ℤ)) : R :=
  y (.inl μ.1) * auxDef_2787 y μ.2

private def auxDef_8490 {R : Type} [CommRing R] (b D : ℕ) (y : Φ ⊕ η ⊕ η → R) (f : ψ × Φ) : R :=
  auxDef_2989 y (𝒞.β f.1) ^ b * y (.inl f.2) ^ D

private def optionDef_141 {R : Type} [CommRing R] (inv : Φ → Φ) (y : Φ ⊕ η ⊕ η → R) (f : ψ × Φ) :
    ζ ⊕ Option Φ → R :=
  Sum.elim (fun i => (𝒞.z f.1 i).elim 0 (auxDef_2989 y)) fun o =>
    o.elim 1 (fun l => y (.inl l)) * y (.inl (inv f.2))

private theorem eq_of_ring_hom_lem_398 {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R')
    (y : Φ ⊕ η ⊕ η → R) (e : η → ℤ) : φ (auxDef_2787 y e) = auxDef_2787 (fun l => φ (y l)) e := by
  simp only [auxDef_2787, map_prod, map_mul, map_pow]

private theorem eq_of_ring_hom_lem_319 {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R')
    (y : Φ ⊕ η ⊕ η → R) (μ : Φ × (η → ℤ)) : φ (auxDef_2989 y μ) = auxDef_2989 (fun l => φ (y l)) μ := by
  simp only [auxDef_2989, map_mul, eq_of_ring_hom_lem_398]

private theorem eq_of_ring_hom_lem_81 {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (b D : ℕ)
    (y : Φ ⊕ η ⊕ η → R) (f : ψ × Φ) :
    φ (auxDef_8490 𝒞 b D y f) = auxDef_8490 𝒞 b D (fun l => φ (y l)) f := by
  simp only [auxDef_8490, map_mul, map_pow, eq_of_ring_hom_lem_319]

private theorem eq_of_ring_hom_option_lem_4 {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (inv : Φ → Φ)
    (y : Φ ⊕ η ⊕ η → R) (f : ψ × Φ) (i : ζ ⊕ Option Φ) :
    φ (optionDef_141 𝒞 inv y f i) = optionDef_141 𝒞 inv (fun l => φ (y l)) f i := by
  rcases i with i | (_ | l)
  · cases h : 𝒞.z f.1 i <;> simp [optionDef_141, h, eq_of_ring_hom_lem_319]
  · simp [optionDef_141]
  · simp [optionDef_141]

private theorem prod_lem_90 {W : Type} [CommRing W] (v : Φ → W) (u : η → Wˣ) (e : η → ℤ) :
    auxDef_2787 (Sum.elim v (Sum.elim (fun j => (u j : W)) fun j => ((u j)⁻¹ : Wˣ))) e =
      ((∏ j, u j ^ e j : Wˣ) : W) := by
  rw [Units.coe_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [Sum.elim_inr, Sum.elim_inl]
  conv_rhs => rw [← Int.toNat_sub_toNat_neg (e j)]
  rw [zpow_sub, zpow_natCast, zpow_natCast, ← inv_pow, Units.val_mul, Units.val_pow_eq_pow_val,
    Units.val_pow_eq_pow_val]

private theorem aux_lem_32654 {W : Type} [CommRing W] (b D : ℕ) (v : Φ → W) (u : η → Wˣ)
    (f : ψ × Φ) :
    auxDef_8490 𝒞 b D (Sum.elim v (Sum.elim (fun j => (u j : W)) fun j => ((u j)⁻¹ : Wˣ))) f =
      𝒞.auxDef_10592 b D v u f := by
  simp only [auxDef_8490, auxDef_2989, prod_lem_90, Sum.elim_inl, AuxNs471.auxDef_10592, AuxNs471.aux_sym_5421,
    prodDef_66]

private theorem aux_lem_7817 {W : Type} [CommRing W] (inv : Φ → Φ) (v : Φ → W) (u : η → Wˣ)
    (f : ψ × Φ) :
    optionDef_141 𝒞 inv (Sum.elim v (Sum.elim (fun j => (u j : W)) fun j => ((u j)⁻¹ : Wˣ))) f =
      𝒞.optionDef_88 inv v u f := by
  have hm : auxDef_2989 (Sum.elim v (Sum.elim (fun j => (u j : W)) fun j => ((u j)⁻¹ : Wˣ))) =
      prodDef_66 v u :=
    funext fun μ => by simp only [auxDef_2989, prod_lem_90, Sum.elim_inl, prodDef_66]
  funext i
  rcases i with i | o
  · simp only [optionDef_141, AuxNs471.optionDef_88, AuxNs471.aux_sym_201, Sum.elim_inl, hm]
  · simp only [optionDef_141, AuxNs471.optionDef_88, Sum.elim_inr, Sum.elim_inl]

end h_step_36122

private theorem of_mvpoly_ideal_lem_42 {γ A B : Type} [CommRing A] [CommRing B]
    {I : Ideal (MvPolynomial γ ℤ)} (φ : A →+* B) {c : γ → A} (hc : AuxNs1139 I c) :
    AuxNs1139 I fun g => φ (c g) := by
  intro g hg
  have e := comp_aeval_apply (f := c) φ.toIntAlgHom g
  rw [hc g hg, map_zero] at e
  exact e.symm

private theorem coeff_eq_of_witt_mvpoly_lem_2 {γ Φ : Type} {s : ℕ} {𝓜 : AuxNs400 γ s Φ Unit}
    {I : Ideal (MvPolynomial γ ℤ)} (hM : mvpolyPolyIdealDef_4 𝓜 I) {p : ℕ} [Fact p.Prime]
    {c : γ → WittVector p (aux_sym_7932 p)} (hc : AuxNs1139 I c) {S : Type} [CommRing S] [Algebra (aux_sym_7932 p) S]
    {T : aux_sym_3628 p (Fin s) S} {Θ : WittVector p S} {v : aux_sym_3628 p Φ S} (h : AuxNs2342 𝓜 p c T Θ v) (l : Φ) :
    (v l).coeff 0 * (v (𝓜.inv l)).coeff 0 = 1 := by
  have e := (hM (WittVector p S) _ T Θ v
    (of_mvpoly_ideal_lem_42 (WittVector.map (algebraMap (aux_sym_7932 p) S)) hc) h.1 h.2.1 h.2.2).2.1 l
  rw [← WittVector.mul_coeff_zero, e, WittVector.one_coeff_zero]

private theorem coeff_eq_of_witt_prime_lem_3 {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]
    (x y : WittVector p S) (b D : ℕ) : (x ^ b * y ^ D).coeff 0 = x.coeff 0 ^ b * y.coeff 0 ^ D := by
  simp only [← WittVector.constantCoeff_apply, map_mul, map_pow]

private theorem coeff_eq_of_witt_prime_lem {p n : ℕ} [Fact p.Prime] (hn : 0 < n) {S : Type}
    [CommRing S] {x y : WittVector p S} (h : WittVector.truncate n x = WittVector.truncate n y) :
    x.coeff 0 = y.coeff 0 := by
  have := congrArg (fun t => TruncatedWittVector.coeff ⟨0, hn⟩ t) h
  simpa [WittVector.coeff_truncate] using this

theorem aux_lem_21207 : auxDef_5835 := by
  intro hComp h_step_8321 γ Φ η ψ ζ _ _ _ s 𝓜 I 𝒞 n g k b hV hn p _ c hc h_step_39906
  classical
  obtain ⟨m, h_step_17007, hF, hA, aux_sym_1065, h_step_2921, vr, Γ, hrep, hcov⟩ := hComp γ Φ s 𝓜 I n g hV hn p c hc
  have hM : mvpolyPolyIdealDef_4 𝓜 I := hV.1
  have aux_sym_2439 : p ^ (n - 1) ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  unfold wittAlgHomDef at h_step_39906
  choose Q hQ using fun i => h_step_39906 (h_step_17007 i) (aux_sym_1065 i) (h_step_2921 i) (vr i) (hrep i).1 (hrep i).2.1
  choose R hR using fun i f => (hQ i).2.2 f
  let P : AuxNs536 (aux_sym_7932 p) n Φ := ∑ j, aux_decl_236 hn (Γ j) ^ p ^ (n - 1) * Q j ^ b
  let aux_sym_4259 : ψ × Φ → AuxStruct4 (aux_sym_7932 p) fun _ : ζ ⊕ Option Φ => n := fun f =>
    ∑ j, mvpolyCoeffSumDef_3 (ζ := ζ) hn (2 * g) (Γ j) ^ p ^ (n - 1) *
      optionDef_100 (Φ := Φ) (aux_sym_7932 p) (R j f.1) ^ b
  have hPdeg : P ∈ submoduleDef_45 p (fun _ : Φ => n) (aux_sym_7932 p) 1 ((b * k + 2 * g : ℕ) : ℝ) :=
    Submodule.sum_mem _ fun j _ => aux_sym_6652 (aux_sym_3570
      (mem_of_mvpoly_lem_68 hn (Γ j) (2 * g) (hrep j).2.2.1) (aux_mem_lem_1507 (hQ j).1 b))
      (le_of_eq (by push_cast; ring))
  have h_step_51560 : ∀ f, aux_sym_4259 f ∈
      submoduleDef_45 p (fun _ : ζ ⊕ Option Φ => n) (aux_sym_7932 p) 1 ((b * k + 2 * g : ℕ) : ℝ) := fun f =>
    Submodule.sum_mem _ fun j _ => aux_sym_6652 (aux_sym_3570
      (option_mem_of_mvpoly_lem hn (2 * g) (Γ j) (hrep j).2.2.1)
      (aux_mem_lem_1507 (option_mem_of_prime_lem (hR j f.1).1) b)) (le_of_eq (by push_cast; ring))
  have h_step_13452 : ∀ {S : Type} [CommRing S] [Algebra (aux_sym_7932 p) S] (v : aux_sym_3628 p Φ S), ev (aux_sym_7932 p) _ v P =
      ∑ j, aeval (fun l => (v l).coeff 0) (Γ j) ^ p ^ (n - 1) * ev (aux_sym_7932 p) _ v (Q j) ^ b := by
    intro S _ _ v
    simp only [P, map_sum, map_mul, map_pow, coeff_of_mvpoly_lem_26]
  have h_step_4339 : ∀ i, ev (aux_sym_7932 p) _ (vr i) P =
      aeval (fun l => (vr i l).coeff 0) (Γ i) ^ p ^ (n - 1) * ev (aux_sym_7932 p) _ (vr i) (Q i) ^ b := by
    intro i
    rw [h_step_13452, Finset.sum_eq_single i]
    · intro j _ hj
      have h0 : aeval (fun l => (vr i l).coeff 0) (Γ j) = 0 := by
        by_contra h
        exact hj (((hrep j).2.2.2 i).1 h)
      rw [h0, zero_pow aux_sym_2439, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ i) h
  have h_step_20819 : ∀ i, ev (aux_sym_7932 p) _ (vr i) P ≠ 0 := fun i => by
    rw [h_step_4339]
    exact mul_ne_zero (pow_ne_zero _ (((hrep i).2.2.2 i).2 rfl)) (pow_ne_zero _ (hQ i).2.1)
  have aux_sym_6778 : ∀ (Ω' : Type) [Field Ω'] [Algebra (aux_sym_7932 p) Ω'] (v' : aux_sym_3628 p Φ Ω') (i : Fin m)
      (χ : h_step_17007 i →ₐ[aux_sym_7932 p] Ω'), (∀ f, ∀ j < n, χ ((vr i f).coeff j) = (v' f).coeff j) →
      ∀ l, WittVector.truncate n (WittVector.map (χ : h_step_17007 i →+* Ω') (vr i l)) =
        WittVector.truncate n (v' l) := by
    intro Ω' _ _ v' i χ hχ l
    refine TruncatedWittVector.ext fun j => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff]
    exact hχ l j j.2
  have h_step_22978 : auxDef_293 𝓜 p n c P := by
    intro Ω' _ _ T' aux_sym_2771 v' hW hinj
    obtain ⟨i, χ, hχ⟩ := hcov Ω' T' aux_sym_2771 v' hW hinj
    have hz : ev (aux_sym_7932 p) (fun _ : Φ => n) (aux_sym_3628.map (χ : h_step_17007 i →+* Ω') (vr i)) = ev (aux_sym_7932 p) _ v' :=
      aux_eq_lem_8218 fun l => aux_sym_6778 Ω' v' i χ hχ l
    rw [← hz, ← aux_eq_lem_16167]
    exact (map_ne_zero_iff χ (RingHom.injective (χ : h_step_17007 i →+* Ω'))).2 (h_step_20819 i)
  let U := aux_sym_3790 p (fun _ : Φ ⊕ η ⊕ η => n) (aux_sym_7932 p)
  let Diff : ψ × Φ → AuxNs536 (aux_sym_7932 p) n (Φ ⊕ η ⊕ η) := fun f =>
    ev (aux_sym_7932 p) (fun _ : Φ => n) (fun l => U (.inl l)) P -
      (auxDef_8490 𝒞 b (2 * g) U f).coeff 0 ^ p ^ (n - 1) * ev (aux_sym_7932 p) _ (optionDef_141 𝒞 𝓜.inv U f) (aux_sym_4259 f)
  have h_step_44120 : ∀ f {S : Type} [CommRing S] [Algebra (aux_sym_7932 p) S] (x : aux_sym_3628 p (Φ ⊕ η ⊕ η) S),
      ev (aux_sym_7932 p) _ x (Diff f) = ev (aux_sym_7932 p) _ (fun l => x (.inl l)) P -
        (auxDef_8490 𝒞 b (2 * g) x f).coeff 0 ^ p ^ (n - 1) *
          ev (aux_sym_7932 p) _ (optionDef_141 𝒞 𝓜.inv x f) (aux_sym_4259 f) := by
    intro f S _ _ x
    set φ := ev (aux_sym_7932 p) (fun _ : Φ ⊕ η ⊕ η => n) x with hφ
    have hU : ∀ l, WittVector.truncate n
        (WittVector.map (φ : AuxNs536 (aux_sym_7932 p) n (Φ ⊕ η ⊕ η) →+* S) (U l)) = WittVector.truncate n (x l) :=
      fun l => witt_lem_63 (dep := fun _ : Φ ⊕ η ⊕ η => n) (K := aux_sym_7932 p) x l
    have h1 : φ (ev (aux_sym_7932 p) (fun _ : Φ => n) (fun l => U (.inl l)) P) =
        ev (aux_sym_7932 p) _ (fun l => x (.inl l)) P := by
      rw [aux_eq_lem_16167]
      exact DFunLike.congr_fun (aux_eq_lem_8218 fun l => hU (.inl l)) P
    have h2 : φ ((auxDef_8490 𝒞 b (2 * g) U f).coeff 0) = (auxDef_8490 𝒞 b (2 * g) x f).coeff 0 := by
      have e1 := WittVector.map_coeff (φ : AuxNs536 (aux_sym_7932 p) n (Φ ⊕ η ⊕ η) →+* S)
        (auxDef_8490 𝒞 b (2 * g) U f) 0
      rw [RingHom.coe_coe] at e1
      rw [← e1, eq_of_ring_hom_lem_81]
      refine coeff_eq_of_witt_prime_lem hn ?_
      rw [eq_of_ring_hom_lem_81 𝒞 (WittVector.truncate n), eq_of_ring_hom_lem_81 𝒞 (WittVector.truncate n)]
      simp only [hU]
    have h3 : φ (ev (aux_sym_7932 p) _ (optionDef_141 𝒞 𝓜.inv U f) (aux_sym_4259 f)) =
        ev (aux_sym_7932 p) _ (optionDef_141 𝒞 𝓜.inv x f) (aux_sym_4259 f) := by
      rw [aux_eq_lem_16167]
      refine DFunLike.congr_fun (aux_eq_lem_8218 fun i => ?_) (aux_sym_4259 f)
      change WittVector.truncate n (WittVector.map _ (optionDef_141 𝒞 𝓜.inv U f i)) = _
      rw [eq_of_ring_hom_option_lem_4, eq_of_ring_hom_option_lem_4 𝒞 (WittVector.truncate n),
        eq_of_ring_hom_option_lem_4 𝒞 (WittVector.truncate n)]
      simp only [hU]
    simp only [Diff, map_sub, map_mul, map_pow, h1, h2, h3]
  refine ⟨P, hPdeg, h_step_22978, fun f => ⟨aux_sym_4259 f, h_step_51560 f, ?_⟩⟩
  intro S _ _ T Θ v u hW
  have hgen : ∀ (Ω' : Type) [Field Ω'] [Algebra (aux_sym_7932 p) Ω'] T' aux_sym_2771 (v' : aux_sym_3628 p Φ Ω')
      (u' : η → (WittVector p Ω')ˣ), AuxNs2342 𝓜 p c T' aux_sym_2771 v' →
      Function.Injective (ev (aux_sym_7932 p) (fun _ : Fin s => n) T') → ev (aux_sym_7932 p) _ (Sum.elim v'
        (Sum.elim (fun j => u' j) fun j => ((u' j)⁻¹ : (WittVector p Ω')ˣ))) (Diff f) = 0 := by
    intro Ω' _ _ T' aux_sym_2771 v' u' hW' hinj
    obtain ⟨i, χ, hχ⟩ := hcov Ω' T' aux_sym_2771 v' hW' hinj
    let _ : Algebra (h_step_17007 i) Ω' := (χ : h_step_17007 i →+* Ω').toAlgebra
    have : IsScalarTower (aux_sym_7932 p) (h_step_17007 i) Ω' :=
      IsScalarTower.of_algebraMap_eq fun a => (χ.commutes a).symm
    have hx : ev (aux_sym_7932 p) (fun _ : Φ ⊕ η ⊕ η => n) (Sum.elim v'
        (Sum.elim (fun j => (u' j : WittVector p Ω')) fun j => ((u' j)⁻¹ : (WittVector p Ω')ˣ))) =
        ev (aux_sym_7932 p) _ (Sum.elim (aux_sym_3628.map (algebraMap (h_step_17007 i) Ω') (vr i)) (Sum.elim
          (fun j => (u' j : WittVector p Ω')) fun j => ((u' j)⁻¹ : (WittVector p Ω')ˣ))) := by
      refine aux_eq_lem_8218 fun l => ?_
      rcases l with l | l
      · exact (aux_sym_6778 Ω' v' i χ hχ l).symm
      · rfl
    rw [hx, h_step_44120, sub_eq_zero, aux_lem_32654, aux_lem_7817]
    simp only [Sum.elim_inl]
    have h_step_49824 : ∀ l, (aux_sym_3628.map (algebraMap (h_step_17007 i) Ω') (vr i) l).coeff 0 =
        algebraMap (h_step_17007 i) Ω' ((vr i l).coeff 0) := fun l => WittVector.map_coeff _ _ _
    have hinv : (aux_sym_3628.map (algebraMap (h_step_17007 i) Ω') (vr i) f.2).coeff 0 *
        (aux_sym_3628.map (algebraMap (h_step_17007 i) Ω') (vr i) (𝓜.inv f.2)).coeff 0 = 1 := by
      rw [h_step_49824, h_step_49824, ← map_mul, coeff_eq_of_witt_mvpoly_lem_2 hM hc (hrep i).1, map_one]
    have hΓ : ∀ j, aeval (fun l => (aux_sym_3628.map (algebraMap (h_step_17007 i) Ω') (vr i) l).coeff 0) (Γ j) =
        algebraMap (h_step_17007 i) Ω' (aeval (fun l => (vr i l).coeff 0) (Γ j)) := fun j => by
      simp only [h_step_49824]
      exact aeval_algebraMap_apply Ω' (fun l => (vr i l).coeff 0) (Γ j)
    rw [h_step_13452, AuxNs471.auxDef_10592, coeff_eq_of_witt_prime_lem_3]
    simp only [aux_sym_4259, map_sum, map_mul, map_pow, alg_hom_coeff_eq_of_mvpoly_lem_6, eq_of_option_lem_29, Finset.mul_sum,
      AuxNs471.optionDef_88, Sum.elim_inr, Sum.elim_inl, Option.elim, WittVector.mul_coeff_zero, one_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show ∀ (a y H R : Ω'), (a ^ b * y ^ (2 * g)) ^ p ^ (n - 1) * (H ^ p ^ (n - 1) * R ^ b) =
        (y ^ (2 * g) * H) ^ p ^ (n - 1) * (a ^ p ^ (n - 1) * R) ^ b from fun a y H R => by ring,
      alg_hom_coeff_eq_of_mvpoly_lem_3 (Γ j) (2 * g) (hrep j).2.2.1 _ _ _ hinv]
    by_cases hj : j = i
    · subst hj
      have e : ev (aux_sym_7932 p) _ (aux_sym_3628.map (algebraMap (h_step_17007 j) Ω') (vr j)) (Q j) =
          algebraMap (h_step_17007 j) Ω' (ev (aux_sym_7932 p) _ (vr j) (Q j)) :=
        (aux_eq_lem_16167 (IsScalarTower.toAlgHom (aux_sym_7932 p) (h_step_17007 j) Ω') (vr j) (Q j)).symm
      rw [e, (hR j f.1).2 Ω' u', aux_sym_530]
    · have h0 : aeval (fun l => (vr i l).coeff 0) (Γ j) = 0 := by
        by_contra h
        exact hj (((hrep j).2.2.2 i).1 h)
      rw [hΓ j, h0, map_zero, zero_pow aux_sym_2439, zero_mul, zero_mul]
  have hz := h_step_8321 γ Φ η s 𝓜 I hM p n c (Diff f) hc hn hgen S T Θ v u hW
  rw [h_step_44120, sub_eq_zero, aux_lem_32654, aux_lem_7817] at hz
  simp only [Sum.elim_inl] at hz
  rw [aux_sym_530]
  exact hz

end aux_sym_5167.V.AuxNs391

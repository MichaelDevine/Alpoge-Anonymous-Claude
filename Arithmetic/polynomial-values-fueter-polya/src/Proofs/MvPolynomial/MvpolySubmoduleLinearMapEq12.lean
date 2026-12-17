import Proofs.Measure.MeasureMvpolyTrace

open scoped BigOperators NNReal
noncomputable section
namespace aux_sym_5167.AuxNs6095
open aux_sym_4249 aux_sym_4249.AuxStruct26 MvPolynomial
open aux_sym_4249.AuxNs4096 (aux_sym_7815)
open aux_sym_4249.AuxNs4096.AuxNs5507 (aux_sym_7328 AuxStruct92 aux_sym_5591 aux_sym_10603 aux_sym_325)
open aux_sym_4249.AuxNs4096.aux_sym_9450 (aux_sym_87 aux_sym_384 AuxStruct4 aux_sym_8139 aux_sym_5392 aux_decl_558 aux_sym_10383 submoduleDef_87 submoduleDef_126 AuxNs172 submoduleDef_41 submoduleComapDef aux_sym_5845 wittDef_21)

section Degrees
variable {p : ℕ} {ι : Type} {dep : ι → ℕ}

private theorem sum_lem_42 [Fintype ι] [DecidableEq ι] (ω : ι → ℝ) (a : aux_sym_87 dep) :
    aux_sym_10383 p ω a = ∑ l, ω l * aux_sym_10383 p (aux_sym_5845 {l}) a := by
  simp only [aux_sym_10383, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finset.sum_eq_single β.1.1 (fun l _ hl => by simp [aux_sym_5845, Ne.symm hl]) (by simp)]
  simp only [aux_sym_5845, Finset.mem_singleton, ↓reduceIte, nsmul_eq_mul]
  ring

private theorem aux_le_lem_10217 (a : aux_sym_87 dep) : 0 ≤ aux_sym_10383 p 1 a := by
  simp only [aux_sym_10383, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, nsmul_eq_mul]
  exact Finset.sum_nonneg fun β _ => by positivity

private theorem lt_of_prime_lem_23 [Fact p.Prime] {a : aux_sym_87 dep} (ha : a ≠ 0) : 0 < aux_sym_10383 p 1 a := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  simp only [aux_sym_10383, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, nsmul_eq_mul]
  obtain ⟨β, hβ⟩ := Finsupp.support_nonempty_iff.2 ha
  refine Finset.sum_pos (fun β hβ => ?_) ⟨β, hβ⟩
  have : 0 < a β := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hβ)
  positivity

private theorem aux_mem_lem_2642 {K : Type} [CommRing K] {N : ℝ} (φ : AuxStruct4 K dep) {g : AuxStruct4 K dep}
    (hg : g ∈ submoduleDef_126 p dep K 1 N) : φ * g ∈ submoduleDef_126 p dep K 1 N := by
  have hs : IsUpperSet {a : aux_sym_87 dep | N ≤ aux_sym_10383 p 1 a} := fun a b hab ha => by
    obtain ⟨c, rfl⟩ := exists_add_of_le hab
    change N ≤ aux_sym_10383 p 1 (a + c)
    simp only [aux_sym_10383, map_add]
    exact (show N ≤ aux_sym_10383 p 1 a from ha).trans (le_add_of_nonneg_right (aux_le_lem_10217 c))
  exact (restrictSupportIdeal K _ hs).mul_mem_left φ hg

private theorem mem_of_prime_lem_7 [Fact p.Prime] {K : Type} [CommRing K] {N : ℝ} {u g : AuxStruct4 K dep}
    (hu : constantCoeff u = 1) (h : u * g ∈ submoduleDef_126 p dep K 1 N) : g ∈ submoduleDef_126 p dep K 1 N := by
  classical
  rw [submoduleDef_126, mem_restrictSupport_iff] at h ⊢
  by_contra aux_sym_8036
  obtain ⟨a, ha, haN⟩ := Set.not_subset.1 aux_sym_8036
  obtain ⟨c, hc, aux_sym_2099⟩ := (g.support.filter fun a => aux_sym_10383 p 1 a < N).exists_min_image (aux_sym_10383 p 1)
    ⟨a, Finset.mem_filter.2 ⟨ha, lt_of_not_ge haN⟩⟩
  obtain ⟨hcg, h_step_7475⟩ := Finset.mem_filter.1 hc
  have h0 : (u * g).coeff c = 0 := by
    by_contra h1
    exact absurd (h (mem_support_iff.2 h1)) (not_le.2 h_step_7475)
  rw [coeff_mul, Finset.sum_eq_single (0, c)] at h0
  · rw [← constantCoeff_eq, hu, one_mul] at h0
    exact mem_support_iff.1 hcg h0
  · rintro ⟨x, y⟩ hxy hne'
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hxy
    have hx : x ≠ 0 := by
      rintro rfl
      exact hne' (by simp_all)
    by_cases hy : g.coeff y = 0
    · rw [hy, mul_zero]
    · have aux_sym_1264 : aux_sym_10383 p 1 (x + y) = aux_sym_10383 p 1 x + aux_sym_10383 p 1 y := map_add (Finsupp.weight _) x y
      have hlt : aux_sym_10383 p 1 y < aux_sym_10383 p 1 c := by
        rw [← hxy]
        change aux_sym_10383 p 1 y < aux_sym_10383 p 1 (x + y)
        linarith [lt_of_prime_lem_23 (p := p) hx]
      exact absurd (aux_sym_2099 y (Finset.mem_filter.2 ⟨mem_support_iff.2 hy, hlt.trans h_step_7475⟩))
        (not_le.2 hlt)
  · intro h'
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add c)) h'

variable [Fintype ι] [DecidableEq ι]

private theorem sum_eq_lem_760 (ω : ι → ℝ) (t : aux_sym_384 dep → ℕ) :
    sumDef_110 p ω t = ∑ l, ω l * ∑ β ∈ aux_sym_325 dep {l}, auxDef_8919 p t β := by
  simp only [sumDef_110, aux_sym_325, Finset.mul_sum, Finset.mem_singleton]
  rw [← Finset.sum_fiberwise Finset.univ (fun β : aux_sym_384 dep => β.1.1)]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun β hβ => ?_
  rw [(Finset.mem_filter.1 hβ).2]

private theorem eq_of_sum_lem_28 {a : aux_sym_87 dep} {t : aux_sym_384 dep → ℕ}
    (h : ∀ l, aux_sym_10383 p (aux_sym_5845 {l}) a = ∑ β ∈ aux_sym_325 dep {l}, auxDef_8919 p t β) (ω : ι → ℝ) :
    aux_sym_10383 p ω a = sumDef_110 p ω t := by
  rw [sum_lem_42, sum_eq_lem_760]
  exact Finset.sum_congr rfl fun l _ => by rw [h l]

private theorem sum_eq_of_finset_lem_142 (T : Finset ι) (t : aux_sym_384 dep → ℕ) :
    sumDef_110 p (aux_sym_5845 T) t = ∑ β ∈ aux_sym_325 dep T, auxDef_8919 p t β := by
  simp [sumDef_110, aux_sym_325, aux_sym_5845, Finset.sum_filter]
end Degrees

section aux_sym_5890
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
  {Z : AuxStruct160 p dep} {h : ℕ}

private def auxDef_2758 (ρ : Z.aux_sym_5890 h) (f : Module.Dual (aux_sym_7328 p) Z.N.toAuxStruct26.W) (v : Z.N.toAuxStruct26.W) :
    AuxStruct4 (aux_sym_7328 p) dep :=
  AddMonoidAlgebra.ofCoeff (Finsupp.mapRange (fun g : Z.N.toAuxStruct26.subalgebraDef_25 => f (g.1 v)) (by simp) ρ.π)

private theorem coeff_eq_lem_16 (ρ : Z.aux_sym_5890 h) (f : Module.Dual (aux_sym_7328 p) Z.N.toAuxStruct26.W)
    (v : Z.N.toAuxStruct26.W) (a : aux_sym_87 dep) : (auxDef_2758 ρ f v).coeff a = f ((ρ.π a).1 v) := rfl

private theorem aux_eq_lem_7098 (ρ : Z.aux_sym_5890 h) (f : Module.Dual (aux_sym_7328 p) Z.N.toAuxStruct26.W)
    (v w : Z.N.toAuxStruct26.W) :
    auxDef_2758 ρ f (v + w) = auxDef_2758 ρ f v + auxDef_2758 ρ f w := by
  ext a
  simp [coeff_eq_lem_16]

private theorem aux_eq_lem_8413 (ρ : Z.aux_sym_5890 h) (f : Module.Dual (aux_sym_7328 p) Z.N.toAuxStruct26.W) (c : aux_sym_7328 p)
    (v : Z.N.toAuxStruct26.W) : auxDef_2758 ρ f (c • v) = C c * auxDef_2758 ρ f v := by
  ext a
  simp [coeff_eq_lem_16, coeff_C_mul]

private theorem aux_mem_lem_1632 (ρ : Z.aux_sym_5890 h) (f : Module.Dual (aux_sym_7328 p) Z.N.toAuxStruct26.W)
    (v : Z.N.toAuxStruct26.W) {N : ℝ} (hN : N ≤ h) (β : aux_sym_384 dep) :
    auxDef_2758 ρ f ((Z.ϱ (X β)).1 v) - X β * auxDef_2758 ρ f v ∈ submoduleDef_126 p dep (aux_sym_7328 p) 1 N := by
  classical
  rw [submoduleDef_126, mem_restrictSupport_iff]
  intro a ha
  by_contra hlt
  refine mem_support_iff.1 ha ?_
  have hl := congrArg (fun g : Z.N.toAuxStruct26.subalgebraDef_25 => f (g.1 v))
    (ρ.linear β a ((le_of_lt (not_le.1 hlt)).trans hN))
  simp only [Subalgebra.coe_mul, Module.End.mul_apply] at hl
  rw [coeff_sub, coeff_eq_lem_16, hl, coeff_X_mul']
  by_cases hβ : a β = 0
  · simp [hβ]
  · simp [hβ, coeff_eq_lem_16]

private theorem aux_mem_lem_2413 (ρ : Z.aux_sym_5890 h) (f : Module.Dual (aux_sym_7328 p) Z.N.toAuxStruct26.W) {N : ℝ}
    (hN : N ≤ h) (φ : AuxStruct4 (aux_sym_7328 p) dep) :
    ∀ v, auxDef_2758 ρ f ((Z.ϱ φ).1 v) - φ * auxDef_2758 ρ f v ∈ submoduleDef_126 p dep (aux_sym_7328 p) 1 N := by
  induction φ using MvPolynomial.induction_on with
  | C c =>
    intro v
    have hc : Z.ϱ (C c) = algebraMap (aux_sym_7328 p) Z.N.toAuxStruct26.subalgebraDef_25 c := by
      rw [← MvPolynomial.algebraMap_eq]
      exact Z.ϱ.commutes c
    rw [hc, show (algebraMap (aux_sym_7328 p) Z.N.toAuxStruct26.subalgebraDef_25 c).1 v = c • v from rfl, aux_eq_lem_8413,
      sub_self]
    exact zero_mem _
  | add φ ψ hφ hψ =>
    intro v
    rw [map_add, Subalgebra.coe_add, LinearMap.add_apply, aux_eq_lem_7098]
    convert add_mem (hφ v) (hψ v) using 1
    ring
  | mul_X φ β hφ =>
    intro v
    rw [map_mul, Subalgebra.coe_mul, Module.End.mul_apply]
    convert add_mem (hφ ((Z.ϱ (X β)).1 v)) (aux_mem_lem_2642 φ (aux_mem_lem_1632 ρ f v hN β))
      using 1
    ring

private theorem eq_of_linear_map_lem_62 {π : ∀ N : ℝ, AuxStruct4 (aux_sym_7328 p) dep →ₗ[aux_sym_7328 p] aux_sym_5392 p dep (aux_sym_7328 p) N}
    {E : (ι → ℤ) → AuxStruct4 (aux_sym_7328 p) dep} (hd : AuxNs172 p dep (aux_sym_7328 p) π E) (ρ : Z.aux_sym_5890 h)
    (f : Module.Dual (aux_sym_7328 p) Z.N.toAuxStruct26.W) {N : ℝ} (hN : N ≤ h) (h_step_16365 : N ≤ p) (φ : AuxStruct4 (aux_sym_7328 p) dep)
    (v : Z.N.toAuxStruct26.W) : π N (auxDef_2758 ρ f ((Z.ϱ φ).1 v)) = π N (φ * auxDef_2758 ρ f v) := by
  rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, hd.ker N h_step_16365]
  exact aux_mem_lem_2413 ρ f hN φ v

private theorem aux_mem_lem_1700 (ρ : Z.aux_sym_5890 h) (f : Module.Dual (aux_sym_7328 p) Z.N.toAuxStruct26.W)
    {s : Set (aux_sym_384 dep → ℕ)} {x : Unit → Z.N.toAuxStruct26.W} (hx : x ∈ (Z.G.aux_sym_60 s).1) {Q : Set (aux_sym_87 dep)}
    (hQ : ∀ a, ∀ t ∈ s, (∀ ω : ι → ℝ, aux_sym_10383 p ω a = sumDef_110 p ω t) → a ∈ Q) :
    auxDef_2758 ρ f (x ()) ∈ restrictSupport (aux_sym_7328 p) Q := by
  classical
  rw [mem_restrictSupport_iff]
  intro a ha
  by_contra h_step_26397
  refine mem_support_iff.1 ha ?_
  have h0 : ρ.π a * Z.G.aux_sym_297 s = 0 := by
    simp only [aux_sym_4249.AuxNs4096.AuxNs5507.AuxNs3239.aux_sym_297, Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_eq_zero fun t _ => ?_
    split_ifs with ht
    · by_contra aux_sym_8036
      exact h_step_26397 (hQ a t ht (eq_of_sum_lem_28 (ρ.degree a t aux_sym_8036)))
    · rw [mul_zero]
  obtain ⟨y, -, rfl⟩ := Submodule.mem_map.1 hx
  rw [coeff_eq_lem_16]
  change f ((ρ.π a).1 ((Z.G.aux_sym_297 s).1 (y ()))) = 0
  rw [← Module.End.mul_apply, ← Subalgebra.coe_mul, h0]
  simp

private theorem eq_zero_of_linear_map_lem_6 {π : ∀ N : ℝ, AuxStruct4 (aux_sym_7328 p) dep →ₗ[aux_sym_7328 p] aux_sym_5392 p dep (aux_sym_7328 p) N}
    {E : (ι → ℤ) → AuxStruct4 (aux_sym_7328 p) dep} (hd : AuxNs172 p dep (aux_sym_7328 p) π E) (ρ : Z.aux_sym_5890 h)
    (f : Module.Dual (aux_sym_7328 p) Z.N.toAuxStruct26.W) {N : ℝ} (h_step_16365 : N ≤ p) {x : Unit → Z.N.toAuxStruct26.W}
    (hx : x ∈ (Z.G.aux_sym_60 {t | N ≤ sumDef_110 p 1 t}).1) : π N (auxDef_2758 ρ f (x ())) = 0 := by
  rw [← LinearMap.mem_ker, hd.ker N h_step_16365]
  exact aux_mem_lem_1700 ρ f hx fun a t ht hat => by
    change N ≤ aux_sym_10383 p 1 a
    rw [hat 1]
    exact ht
end aux_sym_5890

section aux_sym_8238
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
  {π : ∀ N : ℝ, AuxStruct4 (aux_sym_7328 p) dep →ₗ[aux_sym_7328 p] aux_sym_5392 p dep (aux_sym_7328 p) N} {E : (ι → ℤ) → AuxStruct4 (aux_sym_7328 p) dep}

private theorem eq_zero_of_finset_lem_45 (hd : AuxNs172 p dep (aux_sym_7328 p) π E) {N : ℝ} (h_step_16365 : N ≤ p)
    (z : ι → ℤ) (T : Finset ι) (θ : ℝ) {g : AuxStruct4 (aux_sym_7328 p) dep} (hg : g ∈ submoduleDef_87 p dep (aux_sym_7328 p) (aux_sym_5845 T) θ)
    {F : AuxStruct4 (aux_sym_7328 p) dep}
    (hF : F ∈ aux_sym_8139 p dep (aux_sym_7328 p) N) (h_step_9177 : F ∈ submoduleComapDef dep (aux_sym_7328 p) (wittDef_21 p (aux_sym_7328 p) z) (aux_sym_5845 T) θ) :
    π N (E z * g) ⟨F, hF⟩ = 0 := by
  have hmem : π N (E z * g) ∈
      aux_decl_558 p dep (aux_sym_7328 p) N (submoduleComapDef dep (aux_sym_7328 p) (wittDef_21 p (aux_sym_7328 p) z) (aux_sym_5845 T) θ) := by
    rw [← hd.aux_sym_10041 N h_step_16365 z T θ]
    exact Submodule.mem_map_of_mem
      (Submodule.mem_map_of_mem (f := LinearMap.mulLeft (aux_sym_7328 p) (E z)) hg)
  exact (Submodule.mem_dualAnnihilator _).1 hmem ⟨F, hF⟩ h_step_9177

private theorem aux_eq_zero_lem_466 (hd : AuxNs172 p dep (aux_sym_7328 p) π E) {N : ℝ} (h_step_16365 : N ≤ p)
    (τ : ι → ℝ) (hτ : ∀ l, 0 ≤ τ l) (γ : ℝ) {g : AuxStruct4 (aux_sym_7328 p) dep} (hg : g ∈ submoduleDef_126 p dep (aux_sym_7328 p) τ γ)
    {F : AuxStruct4 (aux_sym_7328 p) dep}
    (hF : F ∈ aux_sym_8139 p dep (aux_sym_7328 p) N) (h_step_4180 : F ∈ submoduleDef_41 p dep (aux_sym_7328 p) τ γ) : π N g ⟨F, hF⟩ = 0 := by
  have hmem : π N g ∈ aux_decl_558 p dep (aux_sym_7328 p) N (submoduleDef_41 p dep (aux_sym_7328 p) τ γ) := by
    rw [← hd.aux_sym_3399 N h_step_16365 τ hτ γ]
    exact Submodule.mem_map_of_mem hg
  exact (Submodule.mem_dualAnnihilator _).1 hmem ⟨F, hF⟩ h_step_4180

omit [Fintype ι] in
private theorem aux_le_lem_3739 (N N' : ℝ) (K : aux_sym_7815 (AuxNs4792 ι (ι → ℤ))) :
    submodulePrimeDef_2 p dep N N' K ≤ submoduleDef_41 p dep (aux_sym_7328 p) 1 N' := by
  induction K with
  | atom l => cases l <;> exact inf_le_right
  | sup x y ihx _ => exact inf_le_left.trans ihx
  | inf x y ihx ihy => exact sup_le ihx ihy

variable {Ω : aux_sym_3844.{0} (aux_sym_7328 p)} {κ : ℝ} {X : AuxStruct92 p Ω (aux_sym_10603 dep) κ} {P : aux_sym_5591} {η : ℝ}
  {aux_sym_1100 : AuxNs1353 X P η E} {h : ℕ}

private theorem eval_eq_zero_of_nnreal_finset_lem (hd : AuxNs172 p dep (aux_sym_7328 p) π E) (ρ : aux_sym_1100.aux_sym_5890 h)
    (f : Module.Dual (aux_sym_7328 p) aux_sym_1100.N.toAuxStruct26.W) {e : ℝ} (h_step_45501 : (1 - e) * P.N ≤ h) (h_step_16365 : (1 - e) * P.N ≤ p)
    (hO : aux_sym_1100.L.lift (X.AuxStruct4 P) ≤ aux_sym_1100.G.aux_sym_60 {t | (1 - e) * P.N ≤ sumDef_110 p 1 t})
    (hc : ∀ (ω : ι → ℝ≥0) (γ : ℝ), (∀ l, ω l ≤ 1) → aux_sym_1100.L.lift (aux_sym_2394 X P (.c ω γ)) ≤
      aux_sym_1100.G.aux_sym_60 {t | (γ - e) * P.N ≤ sumDef_110 p (fun l => ω l) t ∨
        (1 - e) * P.N ≤ sumDef_110 p 1 t})
    (hT : ∀ T : Finset ι, ((aux_sym_325 dep T).card : ℝ) * (P.Δ - 6) ≤ e * P.N)
    (K : aux_sym_7815 (AuxNs4792 ι (ι → ℤ))) :
    K.AuxNs366 AuxNs331 → ∀ x ∈ (K.eval aux_sym_1100.aux_decl_200).1, ∀ F (hF : F ∈ aux_sym_8139 p dep (aux_sym_7328 p) ((1 - e) * P.N)),
      F ∈ submodulePrimeDef_2 p dep P.N ((1 - e) * P.N) (K.map (aux_sym_1710 e)) →
        π _ (auxDef_2758 ρ f (x ())) ⟨F, hF⟩ = 0 := by
  induction K with
  | atom l =>
    intro hK x hx F hF h_step_21389
    cases l with
    | t z T θ =>
      have hx' : x ∈ ((aux_sym_1100.G.aux_sym_60 {t | ∑ β ∈ aux_sym_325 dep T, (auxDef_8919 p t β - P.Δ + 6) ≤
        θ * P.N}).linearMapDef_4 (aux_sym_1100.ϱ (E z))).1 ⊔ (aux_sym_1100.L.lift (X.AuxStruct4 P)).1 := hx
      obtain ⟨y, hy, o, ho, rfl⟩ := Submodule.mem_sup.1 hx'
      obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.1 hy
      have h_step_13007 : F ∈ submoduleComapDef dep (aux_sym_7328 p) (wittDef_21 p (aux_sym_7328 p) z) (aux_sym_5845 T) ((θ + e) * P.N) ⊓
        submoduleDef_41 p dep (aux_sym_7328 p) 1 ((1 - e) * P.N) := h_step_21389
      have h_step_9177 := (Submodule.mem_inf.1 h_step_13007).1
      change π _ (auxDef_2758 ρ f ((aux_sym_1100.ϱ (E z)).1 (w ()) + o ())) ⟨F, hF⟩ = 0
      rw [aux_eq_lem_7098, map_add, LinearMap.add_apply, eq_zero_of_linear_map_lem_6 hd ρ f h_step_16365 (hO ho),
        LinearMap.zero_apply, add_zero, eq_of_linear_map_lem_62 hd ρ f h_step_45501 h_step_16365]
      refine eq_zero_of_finset_lem_45 hd h_step_16365 z T _ ?_ hF h_step_9177
      refine aux_mem_lem_1700 ρ f hw fun a t ht hat => ?_
      change aux_sym_10383 p (aux_sym_5845 T) a ≤ (θ + e) * P.N
      have ht' : ∑ β ∈ aux_sym_325 dep T, (auxDef_8919 p t β - P.Δ + 6) ≤ θ * P.N := ht
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
        nsmul_eq_mul, nsmul_eq_mul] at ht'
      rw [hat, sum_eq_of_finset_lem_142]
      have h_step_39840 := hT T
      rw [mul_sub] at h_step_39840
      rw [add_mul]
      linarith
    | c ω γ =>
      have h_step_13007 : F ∈ submoduleDef_41 p dep (aux_sym_7328 p) (fun l => (ω l : ℝ)) ((γ - e) * P.N) ⊓
        submoduleDef_41 p dep (aux_sym_7328 p) 1 ((1 - e) * P.N) := h_step_21389
      have h_step_32600 := (Submodule.mem_inf.1 h_step_13007).1
      have hg := aux_mem_lem_1700 ρ f (hc ω γ hK hx) (Q := {a | (γ - e) * P.N ≤
        aux_sym_10383 p (fun l => (ω l : ℝ)) a} ∪ {a | (1 - e) * P.N ≤ aux_sym_10383 p 1 a}) fun a t ht hat => by
          rcases ht with ht | ht
          · exact Or.inl (show (γ - e) * P.N ≤ aux_sym_10383 p (fun l => (ω l : ℝ)) a by rw [hat]; exact ht)
          · exact Or.inr (show (1 - e) * P.N ≤ aux_sym_10383 p 1 a by rw [hat]; exact ht)
      rw [restrictSupport_eq_span, Set.image_union, Submodule.span_union, ← restrictSupport_eq_span,
        ← restrictSupport_eq_span] at hg
      obtain ⟨g, hg, g', hg', hgg⟩ := Submodule.mem_sup.1 hg
      have h_step_32055 : π ((1 - e) * P.N) g' = 0 := by
        rw [← LinearMap.mem_ker, hd.ker _ h_step_16365]
        exact hg'
      rw [← hgg, map_add, h_step_32055, add_zero]
      exact aux_eq_zero_lem_466 hd h_step_16365 _ (fun l => (ω l).2) _ hg hF h_step_32600
  | sup x y ihx ihy =>
    intro hK v aux_sym_6589 F hF h_step_21389
    have hv' : v ∈ (x.eval aux_sym_1100.aux_decl_200).1 ⊔ (y.eval aux_sym_1100.aux_decl_200).1 := aux_sym_6589
    have h_step_13007 : F ∈ submodulePrimeDef_2 p dep P.N ((1 - e) * P.N) (x.map (aux_sym_1710 e)) ⊓
      submodulePrimeDef_2 p dep P.N ((1 - e) * P.N) (y.map (aux_sym_1710 e)) := h_step_21389
    obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := Submodule.mem_sup.1 hv'
    change π _ (auxDef_2758 ρ f (v₁ () + v₂ ())) ⟨F, hF⟩ = 0
    rw [aux_eq_lem_7098, map_add, LinearMap.add_apply,
      ihx hK.1 v₁ hv₁ F hF (Submodule.mem_inf.1 h_step_13007).1,
      ihy hK.2 v₂ hv₂ F hF (Submodule.mem_inf.1 h_step_13007).2, add_zero]
  | inf x y ihx ihy =>
    intro hK v aux_sym_6589 F hF h_step_21389
    have hv' : v ∈ (x.eval aux_sym_1100.aux_decl_200).1 ⊓ (y.eval aux_sym_1100.aux_decl_200).1 := aux_sym_6589
    have h_step_13007 : F ∈ submodulePrimeDef_2 p dep P.N ((1 - e) * P.N) (x.map (aux_sym_1710 e)) ⊔
      submodulePrimeDef_2 p dep P.N ((1 - e) * P.N) (y.map (aux_sym_1710 e)) := h_step_21389
    obtain ⟨F₁, hF₁, F₂, hF₂, rfl⟩ := Submodule.mem_sup.1 h_step_13007
    have h₁ := aux_le_lem_3739 _ _ _ hF₁
    have h₂ := aux_le_lem_3739 _ _ _ hF₂
    rw [show (⟨F₁ + F₂, hF⟩ : aux_sym_8139 p dep (aux_sym_7328 p) ((1 - e) * P.N)) = ⟨F₁, h₁⟩ + ⟨F₂, h₂⟩ from rfl,
      map_add, ihx hK.1 v (Submodule.mem_inf.1 hv').1 F₁ h₁ hF₁,
      ihy hK.2 v (Submodule.mem_inf.1 hv').2 F₂ h₂ hF₂, add_zero]
end aux_sym_8238

theorem aux_lem_4946 : auxDef_5570 := by
  intro scale aux_sym_3399 p _ ι _ _ dep n a e σ S ρ z K U hK h_step_35436 hU hUK c hc
  obtain ⟨h80, h_step_21241, h2, h_step_43846, -, -, h_step_47979, -⟩ := scale _ n a e σ _ S.sizes rfl
  obtain ⟨-, -, -, hO, h_step_26491⟩ := aux_sym_3399 p ι dep n a e σ S
  obtain ⟨π, hd⟩ := S.dist
  set P := aux_sym_161 (Fintype.card (aux_sym_384 dep)) n a e σ
  have hb : (1 : ℝ) ≤ Fintype.card (aux_sym_384 dep) := by exact_mod_cast S.sizes.blocks
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast S.sizes.order
  have he := S.sizes.aux_sym_10411
  have aux_sym_9715 : (1 : ℝ) ≤ Fintype.card (aux_sym_384 dep) * n := one_le_mul_of_one_le_of_one_le hb hn
  have hσ : 1 ≤ σ := by linarith
  have aux_sym_6804 : 0 ≤ P.N := by linarith
  have heN : 0 ≤ e * P.N := mul_nonneg he.1.le aux_sym_6804
  have hN1 : (1 - e) * P.N ≤ P.N := by linarith [sub_mul 1 e P.N]
  have h_step_16365 : (1 - e) * P.N ≤ p := by linarith [S.prime, le_self_pow₀ hσ (by norm_num : (3 : ℕ) ≠ 0)]
  have h_step_45501 : (1 - e) * P.N ≤ (⌈P.N⌉₊ : ℕ) := hN1.trans (Nat.le_ceil _)
  have hT : ∀ T : Finset ι, ((aux_sym_325 dep T).card : ℝ) * (P.Δ - 6) ≤ e * P.N := fun T => by
    have hcard : ((aux_sym_325 dep T).card : ℝ) ≤ Fintype.card (aux_sym_384 dep) := by
      exact_mod_cast Finset.card_le_univ _
    have h_step_36501 : 0 ≤ P.Δ := by linarith
    nlinarith [mul_le_mul_of_nonneg_right hcard h_step_36501, (aux_sym_325 dep T).card.cast_nonneg (α := ℝ)]
  rw [eq_bot_iff, Sub.aux_iff_lem_969]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hy
  rw [Sub.aux_sym_334]
  funext u
  change (ρ.π c).1 (x ()) = 0
  rw [← Module.forall_dual_apply_eq_zero_iff (aux_sym_7328 p)]
  intro f
  have key : auxDef_2758 ρ f (x ()) ∈ submoduleDef_126 p dep (aux_sym_7328 p) 1 ((1 - e) * P.N) := by
    refine mem_of_prime_lem_7 (hd.aux_sym_3256 z) ?_
    rw [← hd.ker _ h_step_16365, LinearMap.mem_ker]
    ext ⟨F, hF⟩
    have hF' : F ∈ submodulePrimeDef_2 p dep P.N ((1 - e) * P.N) (K.map (aux_sym_1710 e)) ⊔
      (submoduleComapDef dep (aux_sym_7328 p) (wittDef_21 p (aux_sym_7328 p) z) (aux_sym_5845 Finset.univ) (2 * e * P.N) ⊓
        submoduleDef_41 p dep (aux_sym_7328 p) 1 ((1 - e) * P.N)) := h_step_35436 hF
    obtain ⟨F₁, hF₁, F₂, hF₂, rfl⟩ := Submodule.mem_sup.1 hF'
    have h₁ := aux_le_lem_3739 _ _ _ hF₁
    rw [show (⟨F₁ + F₂, hF⟩ : aux_sym_8139 p dep (aux_sym_7328 p) ((1 - e) * P.N)) = ⟨F₁, h₁⟩ + ⟨F₂, hF₂.2⟩ from rfl,
      map_add, LinearMap.zero_apply]
    have hg : auxDef_2758 ρ f (x ()) ∈ submoduleDef_87 p dep (aux_sym_7328 p) (aux_sym_5845 Finset.univ) (2 * e * P.N) :=
      aux_mem_lem_1700 ρ f (hU hx) fun a t ht hat => by
        change aux_sym_10383 p (aux_sym_5845 Finset.univ) a ≤ 2 * e * P.N
        have h1 : aux_sym_5845 (Finset.univ : Finset ι) = 1 := funext fun l => by simp [aux_sym_5845]
        rw [hat, h1]
        exact ht
    rw [eq_zero_of_finset_lem_45 hd h_step_16365 z Finset.univ _ hg hF₂.2 hF₂.1, add_zero,
      ← eq_of_linear_map_lem_62 hd ρ f h_step_45501 h_step_16365]
    exact eval_eq_zero_of_nnreal_finset_lem hd ρ f h_step_45501 h_step_16365 hO h_step_26491 hT K hK _
      (hUK (Submodule.mem_map_of_mem hx)) F₁ h₁ hF₁
  by_contra aux_sym_8036
  exact not_le.2 hc (((mem_restrictSupport_iff (aux_sym_7328 p)).1 key)
    (mem_support_iff.2 (by rwa [coeff_eq_lem_16])))

end aux_sym_5167.AuxNs6095

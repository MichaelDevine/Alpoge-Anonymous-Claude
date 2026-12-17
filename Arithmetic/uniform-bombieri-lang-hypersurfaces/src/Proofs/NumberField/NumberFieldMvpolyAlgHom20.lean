module
public import Proofs.Scheme.SchemeSheafNumberField10
public import Proofs.Scheme.SchemeSheafNumberField2

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs416.AuxNs5322
open AlgebraicGeometry NumberField TopologicalSpace aux_sym_5167.V.aux_sym_956 aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs416.AuxNs4790

variable {k : Type} [Field k] {V : AuxNs4790 k}

private theorem aux_lem_23541 (x : V.X) : AuxNs5534 x (1 : V.K) :=
  ⟨one_ne_zero, ⟨1, map_one _⟩, by rw [inv_one]; exact ⟨1, map_one _⟩⟩

private theorem aux_lem_25433 {x : V.X} {u : V.K} (hu : AuxNs5534 x u) : ∀ m : ℕ, AuxNs5534 x (u ^ m)
  | 0 => by rw [pow_zero]; exact aux_lem_23541 x
  | m + 1 => by rw [pow_succ]; exact (aux_lem_25433 hu m).mul hu

private theorem aux_lem_29443 {x : V.X} {u : V.K} (hu : AuxNs5534 x u) : ∀ m : ℤ, AuxNs5534 x (u ^ m)
  | .ofNat m => by rw [Int.ofNat_eq_natCast, zpow_natCast]; exact aux_lem_25433 hu m
  | .negSucc m => by rw [zpow_negSucc]; exact (aux_lem_25433 hu (m + 1)).aux_decl_130

private theorem prod_mem_of_finset_lem_22 {x : V.X} {ι : Type} (s : Finset ι) (u : ι → V.K)
    (hu : ∀ a ∈ s, AuxNs5534 x (u a)) :
    AuxNs5534 x (∏ a ∈ s, u a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact aux_lem_23541 x
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hu a (Finset.mem_insert_self a s)).mul
      (ih fun b hb => hu b (Finset.mem_insert_of_mem hb))

section Values
variable {F : Type} [Field F] [Algebra k F] (P : V.AuxStruct13 F)

private theorem aux_lem_32152 : P.aux_sym_42 1 = 1 := by
  rw [← map_one (algebraMap k V.K), AuxStruct13.aux_lem_450, map_one]

private theorem aux_lem_26912 {u : V.K} (hu : AuxNs5534 P.pt u) :
    ∀ m : ℕ, P.aux_sym_42 (u ^ m) = P.aux_sym_42 u ^ m
  | 0 => by rw [pow_zero, pow_zero, aux_lem_32152]
  | m + 1 => by
    rw [pow_succ, pow_succ, P.aux_lem_10141 (aux_lem_25433 hu m).2.1 hu.2.1, aux_lem_26912 hu m]

private theorem aux_eq_lem_15693 {u : V.K} (hu : AuxNs5534 P.pt u) :
    ∀ m : ℤ, P.aux_sym_42 (u ^ m) = P.aux_sym_42 u ^ m
  | .ofNat m => by rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast, aux_lem_26912 P hu]
  | .negSucc m => by
    rw [zpow_negSucc, zpow_negSucc, P.aux_eq_lem_3603 (aux_lem_25433 hu (m + 1)), aux_lem_26912 P hu]

private theorem prod_eq_of_finset_lem_8 {ι : Type} (s : Finset ι) (u : ι → V.K)
    (hu : ∀ a ∈ s, AuxNs5534 P.pt (u a)) :
    P.aux_sym_42 (∏ a ∈ s, u a) = ∏ a ∈ s, P.aux_sym_42 (u a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, aux_lem_32152]
  | insert a s ha ih =>
    have hs : ∀ b ∈ s, AuxNs5534 P.pt (u b) := fun b hb => hu b (Finset.mem_insert_of_mem hb)
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      P.aux_lem_10141 (hu a (Finset.mem_insert_self a s)).2.1 (prod_mem_of_finset_lem_22 s u hs).2.1, ih hs]

private theorem aeval_eq_lem_55 {σ : Type} (τ : σ → V.K) (hτ : ∀ j, AuxNs1037 P.pt (τ j))
    (H : MvPolynomial σ ℤ) :
    AuxNs1037 P.pt (MvPolynomial.aeval τ H) ∧
      P.aux_sym_42 (MvPolynomial.aeval τ H) = MvPolynomial.aeval (P.aux_sym_42 ∘ τ) H := by
  induction H using MvPolynomial.induction_on with
  | C m =>
    have hm : MvPolynomial.aeval τ (MvPolynomial.C m) = algebraMap k V.K (m : k) := by simp
    rw [hm]
    refine ⟨alg_hom_lem_211 _ _, ?_⟩
    rw [AuxStruct13.aux_lem_450]
    simp
  | add p q hp hq =>
    rw [map_add, map_add]
    exact ⟨(aux_sym_5398 P.pt).add_mem hp.1 hq.1, by rw [P.aux_lem_4782 hp.1 hq.1, hp.2, hq.2]⟩
  | mul_X p j hp =>
    rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    exact ⟨(aux_sym_5398 P.pt).mul_mem hp.1 (hτ j), by rw [P.aux_lem_10141 hp.1 (hτ j), hp.2]; rfl⟩

end Values

section Norms
variable (hL : AuxNs1230) {F : Type} [Field F] [NumberField F] (w : aux_sym_9762 F)
include hL

private theorem norm_lt_lem_29 {x : F} (hx : x ≠ 0) : 0 < w.norm x :=
  lt_of_le_of_ne ((hL F).1 w x x).2.2.1 (fun h => hx (((hL F).1 w x x).2.2.2.1.1 h.symm))

private theorem norm_log_eq_lem_10 {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    Real.log (w.norm (x * y)) = Real.log (w.norm x) + Real.log (w.norm y) := by
  rw [((hL F).1 w x y).1, Real.log_mul (norm_lt_lem_29 hL w hx).ne' (norm_lt_lem_29 hL w hy).ne']

private theorem norm_log_eq_zero_lem_2 : Real.log (w.norm 1) = 0 := by
  have h := norm_log_eq_lem_10 hL w (one_ne_zero (α := F)) one_ne_zero
  rw [mul_one] at h
  linarith

private theorem norm_log_eq_lem_3 {x : F} (hx : x ≠ 0) :
    ∀ m : ℕ, Real.log (w.norm (x ^ m)) = m * Real.log (w.norm x)
  | 0 => by rw [pow_zero, norm_log_eq_zero_lem_2 hL w]; simp
  | m + 1 => by
    rw [pow_succ, norm_log_eq_lem_10 hL w (pow_ne_zero m hx) hx, norm_log_eq_lem_3 hx m]
    push_cast
    ring

private theorem norm_log_eq_lem_5 {x : F} (hx : x ≠ 0) :
    ∀ m : ℤ, Real.log (w.norm (x ^ m)) = m * Real.log (w.norm x)
  | .ofNat m => by rw [Int.ofNat_eq_natCast, zpow_natCast, norm_log_eq_lem_3 hL w hx]; simp
  | .negSucc m => by
    rw [zpow_negSucc, ((hL F).1 w (x ^ (m + 1)) 1).2.1, Real.log_inv, norm_log_eq_lem_3 hL w hx,
      Int.cast_negSucc]
    push_cast
    ring

private theorem norm_log_eq_of_finset_lem {ι : Type} (s : Finset ι) (x : ι → F) (hx : ∀ a ∈ s, x a ≠ 0) :
    Real.log (w.norm (∏ a ∈ s, x a)) = ∑ a ∈ s, Real.log (w.norm (x a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, norm_log_eq_zero_lem_2 hL w]
  | insert a s ha ih =>
    have hs : ∀ b ∈ s, x b ≠ 0 := fun b hb => hx b (Finset.mem_insert_of_mem hb)
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      norm_log_eq_lem_10 hL w (hx a (Finset.mem_insert_self a s)) (Finset.prod_ne_zero_iff.2 hs), ih hs]

private theorem log_le_lem_638 (N : ℕ+) : 0 ≤ Real.log (w.bound N) :=
  Real.log_nonneg ((hL F).2.1 w N 1).1

private theorem log_eq_lem_76 (N N' : ℕ+) :
    Real.log (w.bound (N * N')) = Real.log (w.bound N) + Real.log (w.bound N') := by
  have h1 := ((hL F).2.1 w N N').1
  have h2 := ((hL F).2.1 w N' N).1
  rw [((hL F).2.1 w N N').2.1, Real.log_mul (by linarith) (by linarith)]

private theorem log_lem_39 : Real.log (w.bound 1) = 0 := by
  have h := log_eq_lem_76 hL w 1 1
  rw [mul_one] at h
  linarith

private theorem log_eq_lem_103 (N : ℕ+) :
    ∀ m : ℕ, Real.log (w.bound (N ^ m)) = m * Real.log (w.bound N)
  | 0 => by rw [pow_zero, log_lem_39 hL w]; simp
  | m + 1 => by
    rw [pow_succ, log_eq_lem_76 hL w, log_eq_lem_103 N m]
    push_cast
    ring

private theorem log_sum_eq_of_finset_lem_2 {ι : Type} (s : Finset ι) (N : ι → ℕ+) :
    Real.log (w.bound (∏ a ∈ s, N a)) = ∑ a ∈ s, Real.log (w.bound (N a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, log_lem_39 hL w]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, log_eq_lem_76 hL w, ih]

end Norms

private theorem aux_lem_33502 (e : ℕ) (σ : Type) [Finite σ] :
    {H : MvPolynomial σ ℤ | aux_sym_388 e H}.Finite := by
  classical
  let φ : MvPolynomial σ ℤ → (σ → Fin (e + 1)) → ℤ := fun H m =>
    H.coeff (Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ))
  have hsupp : ∀ H : MvPolynomial σ ℤ, aux_sym_388 e H → ∀ m ∈ H.support, ∀ i, m i ≤ e :=
    fun H hH m hm i => (MvPolynomial.monomial_le_degreeOf i hm).trans
      ((MvPolynomial.degreeOf_le_totalDegree H i).trans hH.1)
  have hcoeff : ∀ H : MvPolynomial σ ℤ, aux_sym_388 e H → ∀ m, (H.coeff m).natAbs ≤ 2 ^ e := by
    intro H hH m
    by_cases hm : m ∈ H.support
    · exact (Finset.single_le_sum (f := fun a => (H.coeff a).natAbs) (fun _ _ => Nat.zero_le _)
        hm).trans hH.2
    · rw [MvPolynomial.notMem_support_iff.1 hm]
      simp
  refine Set.Finite.of_finite_image (f := φ) ?_ ?_
  · refine (Set.Finite.pi (t := fun _ => Set.Icc (-(2 ^ e : ℤ)) (2 ^ e))
      fun _ => Set.finite_Icc _ _).subset ?_
    rintro _ ⟨H, hH, rfl⟩ m _
    have h1 := hcoeff H hH (Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ))
    have h2 : |φ H m| ≤ 2 ^ e := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast h1
    exact abs_le.1 h2
  · intro H hH H' h_step_47210 h
    ext m
    by_cases hm : ∀ i, m i ≤ e
    · have := congrFun h (fun i => ⟨m i, Nat.lt_succ_of_le (hm i)⟩)
      simpa [φ] using this
    · push Not at hm
      obtain ⟨i, hi⟩ := hm
      rw [MvPolynomial.notMem_support_iff.1 (fun h' => absurd (hsupp H hH m h' i) (not_le.2 hi)),
        MvPolynomial.notMem_support_iff.1 (fun h' => absurd (hsupp H' h_step_47210 m h' i) (not_le.2 hi))]

private theorem aeval_ne_zero_lem_27 [NumberField k] {n : ℕ} {τ : Fin n → V.K}
    (hτ : AlgebraicIndependent ℚ τ)
    {H : MvPolynomial (Fin n) ℤ} (hH : H ≠ 0) : MvPolynomial.aeval τ H ≠ 0 := by
  rw [← MvPolynomial.aeval_map_algebraMap ℚ]
  intro h
  apply hH
  have h2 : MvPolynomial.map (algebraMap ℤ ℚ) H = 0 := hτ (h.trans (map_zero _).symm)
  exact MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (h2.trans (map_zero _).symm)

private theorem aux_sym_4372 [NumberField k] {q s : ℕ} (𝒜 : V.AuxStruct20 q s) {F : Type} [Field F]
    [NumberField F] [Algebra k F] (P : V.AuxStruct13 F) (hP : ∀ i, P.pt ∈ (𝒜.U i).1) (w : aux_sym_9762 F) :
    ∃ i, 𝒜.auxDef_13083 P w i := by
  let M : Fin (q + 1) → ℝ := fun i => Finset.univ.fold max 1 fun j => w.norm (P.aux_sym_42 (𝒜.t i j))
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ M Finset.univ_nonempty
  refine ⟨i, hP i, fun i' _ B hB aux_sym_7917 j => ?_⟩
  have h1 : M i' ≤ B := (Finset.fold_max_le B).2 ⟨hB, fun j _ => aux_sym_7917 j⟩
  exact ((Finset.le_fold_max _).2 (Or.inr ⟨j, Finset.mem_univ j, le_rfl⟩)).trans
    ((hi i' (Finset.mem_univ _)).trans h1)

private theorem aux_sym_10705 {g g' : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K} (h : g ≤ g')
    (hx : aux_sym_9536 g y x) : aux_sym_9536 g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, ⟨hb.1.trans h, hb.2.trans (Nat.pow_le_pow_right two_pos h)⟩, hz⟩

private theorem prod_mem_lem_22 {ι : Type} [Fintype ι] (D : ι → V.AuxNs84) (n : ι → ℤ)
    (f : V.K) (hreg : ∀ x, AuxNs1037 x (f * ∏ a, (D a).eqn x ^ n a)) (U : V.X.affineOpens)
    (h : ι → V.K)
    (hh : ∀ a, (D a).auxDef_9563 U (h a)) : ∀ x ∈ U.1, AuxNs1037 x (f * ∏ a, h a ^ n a) := by
  intro x hx
  have hsplit : f * ∏ a, h a ^ n a =
      (f * ∏ a, (D a).eqn x ^ n a) * ∏ a, (h a / (D a).eqn x) ^ n a := by
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [← mul_zpow]
    congr 1
    field_simp [(D a).aux_ne_zero_lem_859 x]
  rw [hsplit]
  exact (aux_sym_5398 x).mul_mem (hreg x)
    (prod_mem_of_finset_lem_22 _ _ fun a _ => aux_lem_29443 (hh a x hx) (n a)).2.1

private theorem aux_lem_12518 [NumberField k] (hU : AuxNs965) {q s : ℕ} (𝒜 : V.AuxStruct20 q s)
    (aux_sym_8036 : ∀ i, ∃ x, x ∈ (𝒜.U i).1) (e : ℕ) {ι : Type} [Finite ι] (D : ι → V.AuxNs84) (f : V.K)
    (hf : f ≠ 0) : ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ ∀ x ∉ Z, (∀ i, x ∈ (𝒜.U i).1) ∧ AuxNs5534 x f ∧
      (∀ a, x ∉ (D a).aux_decl_382) ∧ ∀ H : MvPolynomial (Fin V.dim) ℤ, H ≠ 0 → aux_sym_388 e H →
        AuxNs5534 x (MvPolynomial.aeval 𝒜.τ H) := by
  obtain ⟨h1, h2, h3⟩ := hU k V
  let Φ : Set V.K := insert f ((fun H => MvPolynomial.aeval 𝒜.τ H) '' {H | H ≠ 0 ∧ aux_sym_388 e H})
  have hΦ : Φ.Finite := (((aux_lem_33502 e (Fin V.dim)).subset fun H hH => hH.2).image _).insert f
  have h0 : (0 : V.K) ∉ Φ := by
    rintro (h | ⟨H, hH, h⟩)
    · exact hf h.symm
    · exact aeval_ne_zero_lem_27 𝒜.independent hH.1 h
  obtain ⟨Z₁, h_step_36164, h_step_1001⟩ := h1 Φ hΦ h0
  choose Z₂ h_step_20845 h_step_17424 using fun a => h2 (D a)
  let Z₃ : Closeds V.X := ⟨(⋂ i, ((𝒜.U i).1 : Set V.X))ᶜ,
    (isOpen_iInter_of_finite fun i => (𝒜.U i).1.isOpen).isClosed_compl⟩
  have h_step_51621 : Z₃ ≠ ⊤ := by
    intro h
    have hg : genericPoint V.X ∈ Z₃ := by rw [h]; exact trivial
    exact hg (Set.mem_iInter.2 fun i => aux_mem_lem_2726 (aux_sym_8036 i).choose_spec)
  obtain ⟨Z, aux_sym_5944, hle⟩ := h3 (Option (Option ι)) (fun o => o.elim Z₁ fun o' => o'.elim Z₃ Z₂) (by
    rintro (_ | _ | a)
    exacts [h_step_36164, h_step_51621, h_step_20845 a])
  refine ⟨Z, aux_sym_5944, fun x hx => ⟨?_, ?_, ?_, ?_⟩⟩
  · have h_step_27059 : x ∉ Z₃ := fun h => hx (hle (some none) h)
    exact Set.mem_iInter.1 (not_not.1 h_step_27059)
  · exact h_step_1001 x (fun h => hx (hle none h)) f (Set.mem_insert f _)
  · exact fun a h => hx (hle (some (some a)) (h_step_17424 a h))
  · exact fun H hH hb => h_step_1001 x (fun h => hx (hle none h)) _
      (Set.mem_insert_of_mem f ⟨H, ⟨hH, hb⟩, rfl⟩)

end aux_sym_5167.AuxNs416.AuxNs5322

namespace aux_sym_5167.AuxNs416
open NumberField aux_sym_5167.V.aux_sym_956 aux_sym_5167.V.aux_sym_7037 AuxNs4790 AuxNs5322

theorem aux_lem_22107 : AuxNs5322 := by
  intro hL h_step_31185 h_step_13557 h_step_7441 h_step_32577 h_step_26641 G h_step_21497 k _ _ V ι _ D l n f hl hf hreg
  obtain ⟨q, s, 𝒜, aux_sym_8036, heq⟩ := h_step_31185 k V ι D
  choose h hh using heq
  obtain ⟨g, hg⟩ : ∃ g, 𝒜.AuxNs32 g := by
    choose aux_sym_7356 hgs using fun i j => (h_step_13557 k V 𝒜.τ 𝒜.independent).1 (𝒜.t i j)
    refine ⟨q + s + ∑ i, ∑ j, aux_sym_7356 i j, Nat.le_add_right _ _, fun i j => aux_sym_10705 ?_ (hgs i j)⟩
    have h1 : aux_sym_7356 i j ≤ ∑ j, aux_sym_7356 i j :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have h2 : ∑ j, aux_sym_7356 i j ≤ ∑ i, ∑ j, aux_sym_7356 i j :=
      Finset.single_le_sum (f := fun i => ∑ j, aux_sym_7356 i j) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    omega
  have hmem : ∀ i, f * ∏ a, h a i ^ n a ∈ Algebra.adjoin k (Set.range (𝒜.t i)) := fun i =>
    ((𝒜.aux_sym_9165 i) _).1
      (prod_mem_lem_22 D n f hreg (𝒜.U i) (fun a => h a i) fun a => hh a i)
  choose N₁ hN₁ using fun i => h_step_7441 k V (Fin s) (𝒜.t i) _ (hmem i) (aux_decl_18 (G g))
  choose N₂ hN₂ using fun a i =>
    h_step_32577 k V (D a) (l a) (𝒜.U i) (h a i) s (𝒜.t i) (hl a) (hh a i) (𝒜.aux_sym_9165 i)
      (aux_decl_18 (G g))
  obtain ⟨Z, aux_sym_5944, h_step_14199⟩ := aux_lem_12518 h_step_26641 𝒜 aux_sym_8036 (G g) D f hf
  refine ⟨Z, ∏ i, (N₁ i * ∏ a, N₂ a i ^ (n a).natAbs), aux_sym_5944, ?_⟩
  intro F _ _ _ P w hP
  obtain ⟨h_step_36880, hPf, hPs, h_step_31056⟩ := h_step_14199 P.pt hP
  have h_step_29658 : ∀ i j, AuxNs1037 P.pt (𝒜.t i j) := fun i j =>
    ((𝒜.aux_sym_9165 i) (𝒜.t i j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩) P.pt (h_step_36880 i)
  rcases h_step_21497 g k V q s 𝒜 hg F P h_step_36880 with ⟨H, h_step_8519, h_step_53716, h_step_21811⟩ | hb
  · exfalso
    have aux_sym_6589 := (aeval_eq_lem_55 P 𝒜.τ (fun j => h_step_29658 0 (𝒜.base j)) H).2
    rw [h_step_21811] at aux_sym_6589
    exact (P.aux_sym_6882.2 (h_step_31056 H h_step_8519 h_step_53716)) aux_sym_6589
  obtain ⟨i, hi⟩ := aux_sym_4372 𝒜 P h_step_36880 w
  have aux_sym_7917 := hb w i hi
  have h1 := (hN₁ i F P w (h_step_29658 i) aux_sym_7917).2
  have h2 : ∀ a, |l a F P w + Real.log (w.norm (P.aux_sym_42 (h a i)))| ≤ Real.log (w.bound (N₂ a i)) :=
    fun a => hN₂ a i F P w (h_step_36880 i) (hPs a) aux_sym_7917
  have hu : ∀ a, AuxNs5534 P.pt (h a i) := fun a => by
    have he : AuxNs5534 P.pt ((D a).eqn P.pt) := not_not.1 (hPs a)
    have := (hh a i P.pt (h_step_36880 i)).mul he
    rwa [div_mul_cancel₀ _ ((D a).aux_ne_zero_lem_859 P.pt)] at this
  have hne' : ∀ a, P.aux_sym_42 (h a i) ≠ 0 := fun a => P.aux_sym_6882.2 (hu a)
  have aux_sym_706 : P.aux_sym_42 f ≠ 0 := P.aux_sym_6882.2 hPf
  have aux_sym_1515 : P.aux_sym_42 (f * ∏ a, h a i ^ n a) = P.aux_sym_42 f * ∏ a, P.aux_sym_42 (h a i) ^ n a := by
    rw [P.aux_lem_10141 hPf.2.1 (prod_mem_of_finset_lem_22 _ _ fun a _ => aux_lem_29443 (hu a) (n a)).2.1,
      prod_eq_of_finset_lem_8 P _ _ fun a _ => aux_lem_29443 (hu a) (n a)]
    exact congrArg _ (Finset.prod_congr rfl fun a _ => aux_eq_lem_15693 P (hu a) (n a))
  have aux_sym_5417 : Real.log (w.norm (P.aux_sym_42 (f * ∏ a, h a i ^ n a))) =
      Real.log (w.norm (P.aux_sym_42 f)) + ∑ a, (n a : ℝ) * Real.log (w.norm (P.aux_sym_42 (h a i))) := by
    rw [aux_sym_1515, norm_log_eq_lem_10 hL w aux_sym_706 (Finset.prod_ne_zero_iff.2 fun a _ => zpow_ne_zero _ (hne' a)),
      norm_log_eq_of_finset_lem hL w _ _ fun a _ => zpow_ne_zero _ (hne' a)]
    exact congrArg _ (Finset.sum_congr rfl fun a _ => norm_log_eq_lem_5 hL w (hne' a) (n a))
  have hF : Real.log (w.norm (P.aux_sym_42 (f * ∏ a, h a i ^ n a))) ≤ Real.log (w.bound (N₁ i)) := by
    refine Real.log_le_log (norm_lt_lem_29 hL w ?_) h1
    rw [aux_sym_1515]
    exact mul_ne_zero aux_sym_706 (Finset.prod_ne_zero_iff.2 fun a _ => zpow_ne_zero _ (hne' a))
  have h_step_12338 : ∀ a, -((n a : ℝ) * Real.log (w.norm (P.aux_sym_42 (h a i)))) ≤
      (n a : ℝ) * l a F P w + ((n a).natAbs : ℝ) * Real.log (w.bound (N₂ a i)) := by
    intro a
    have habs : -((n a : ℝ) * (l a F P w + Real.log (w.norm (P.aux_sym_42 (h a i))))) ≤
        ((n a).natAbs : ℝ) * Real.log (w.bound (N₂ a i)) := by
      refine (neg_le_abs _).trans ?_
      rw [abs_mul, Nat.cast_natAbs, Int.cast_abs]
      exact mul_le_mul_of_nonneg_left (h2 a) (abs_nonneg _)
    linarith
  have hN : Real.log (w.bound (N₁ i)) + ∑ a, ((n a).natAbs : ℝ) * Real.log (w.bound (N₂ a i)) ≤
      Real.log (w.bound (∏ i, (N₁ i * ∏ a, N₂ a i ^ (n a).natAbs))) := by
    have hi' : Real.log (w.bound (N₁ i)) + ∑ a, ((n a).natAbs : ℝ) * Real.log (w.bound (N₂ a i)) =
        Real.log (w.bound (N₁ i * ∏ a, N₂ a i ^ (n a).natAbs)) := by
      rw [log_eq_lem_76 hL w, log_sum_eq_of_finset_lem_2 hL w]
      exact congrArg _ (Finset.sum_congr rfl fun a _ => (log_eq_lem_103 hL w _ _).symm)
    rw [hi', log_sum_eq_of_finset_lem_2 hL w]
    exact Finset.single_le_sum
      (f := fun i => Real.log (w.bound (N₁ i * ∏ a, N₂ a i ^ (n a).natAbs)))
      (fun _ _ => log_le_lem_638 hL w _) (Finset.mem_univ i)
  have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => h_step_12338 a
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib] at hsum
  linarith

end aux_sym_5167.AuxNs416

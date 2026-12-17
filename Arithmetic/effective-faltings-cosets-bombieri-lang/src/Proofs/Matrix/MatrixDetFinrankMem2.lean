import Proofs.MvPolynomial.MvpolyPolyMatrix95
import Proofs.MvPolynomial.MvpolyMatrixLinearMapEq14

namespace aux_sym_4781.AuxNs5210.AuxNs43

open Matrix Complex ComplexConjugate
variable {m n M M' κ κ' : ℕ} {σ : RingAut ℂ}
section
open Filter Topology

theorem mem_of_tendsto_nhds_lem_8 {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {S : AddSubgroup V}
    (hc : IsClosed (S : Set V)) {g : ℕ → V} (hg : ∀ n, g n ∈ S) {r : ℕ → ℝ} (aux_sym_6612 : ∀ n, 0 < r n)
    (hr : Tendsto r atTop (𝓝 0)) {w : V} (hw : Tendsto (fun n => (r n)⁻¹ • g n) atTop (𝓝 w))
    (s : ℝ) : s • w ∈ S := by
  have t : Tendsto (fun n => (⌊s / r n⌋ : ℝ) * r n) atTop (𝓝 s) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun n => s - r n) (h := fun _ => s)
      (by simpa using hr.const_sub s) tendsto_const_nhds (fun n => ?_) fun n => ?_
    · have := (div_lt_iff₀ (aux_sym_6612 n)).1 (Int.lt_floor_add_one (s / r n))
      simp only
      linarith
    · exact (le_div_iff₀ (aux_sym_6612 n)).1 (Int.floor_le _)
  refine hc.mem_of_tendsto (t.smul hw) (Eventually.of_forall fun n => ?_)
  rw [smul_smul, mul_inv_cancel_right₀ (aux_sym_6612 n).ne', Int.cast_smul_eq_zsmul]
  exact S.zsmul_mem (hg n) _

end

end aux_sym_4781.AuxNs5210.AuxNs43

namespace aux_sym_4781.AuxNs5210

open Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → Type} [∀ i, Fintype (n i)]
  [∀ i, DecidableEq (n i)]

def linearMapDef_21 (i : ι) : auxDef_12653 (Σ i, n i) →ₗ[ℚ] auxDef_12653 (n i) :=
  (LinearMap.funLeft ℚ ℚ (Sigma.mk i)).prodMap (LinearMap.funLeft ℚ ℚ (Sigma.mk i))

def auxDef_7158 (a : ∀ i, auxDef_12653 (n i)) : auxDef_12653 (Σ i, n i) :=
  (fun x => (a x.1).1 x.2, fun x => (a x.1).2 x.2)

def auxDef_5654 {R : Type} (x : (Σ i, n i) → R) (i : ι) : n i → R := fun t => x ⟨i, t⟩

def auxDef_8456 {R : Type} (a : ((Σ i, n i) → R) × ((Σ i, n i) → R)) (i : ι) :
    (n i → R) × (n i → R) :=
  (auxDef_5654 a.1 i, auxDef_5654 a.2 i)

omit [DecidableEq ι] [∀ i, DecidableEq (n i)] in
theorem sum_eq_lem_952 {R : Type} [CommRing R] (x y : (Σ i, n i) → R) :
    x ⬝ᵥ y = ∑ i, auxDef_5654 x i ⬝ᵥ auxDef_5654 y i := Fintype.sum_sigma _

omit [∀ i, DecidableEq (n i)] in
theorem eq_of_matrix_lem_658 {R : Type} [CommRing R] (A : ∀ i,
    Matrix (n i) (n i) R) (x : (Σ i, n i) → R) (i) :
    auxDef_5654 (blockDiagonal' A *ᵥ x) i = A i *ᵥ auxDef_5654 x i := by
  funext t
  change blockDiagonal' A ⟨i, t⟩ ⬝ᵥ x = _
  rw [sum_eq_lem_952, Finset.sum_eq_single i (fun i' _ c => ?_) (by simp)]
  · exact congrArg (· ⬝ᵥ _) (funext fun s => blockDiagonal'_apply_eq _ _ _ _)
  · exact (congrArg (· ⬝ᵥ _) (funext fun s => blockDiagonal'_apply_ne _ _ _ c.symm)).trans
      (zero_dotProduct _)

section
variable {Ω : ∀ i, Matrix (n i) (n i) ℂ}

omit [∀ i, DecidableEq (n i)] in
theorem aux_eq_lem_10786 (a : auxDef_5114 (Σ i, n i)) (i) :
    auxDef_5654 (matrixComplexDef_131 (blockDiagonal' Ω) a) i = matrixComplexDef_131 (Ω i) (auxDef_8456 a i) :=
  congrArg (· + complexDef_592 (auxDef_5654 a.2 i)) (eq_of_matrix_lem_658 Ω
    (complexDef_592 a.1) i)

omit [∀ i, DecidableEq (n i)] in
theorem aux_lem_16229 (h : ∀ i, AuxNs628 (Ω i)) :
    AuxNs628 (blockDiagonal' Ω) := by
  have s : (blockDiagonal' Ω).IsSymm := by
    rw [IsSymm, blockDiagonal'_transpose]
    simp only [fun i => (h i).1.eq]
  refine ⟨s, .of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.2 (s.map _)) fun x hx => ?_⟩
  obtain ⟨⟨i, t⟩, hi⟩ := Function.ne_iff.1 hx
  rw [blockDiagonal'_map _ _ Complex.zero_im, star_trivial, sum_eq_lem_952]
  simp only [eq_of_matrix_lem_658]
  exact Finset.sum_pos' (fun i _ => (h i).2.posSemidef.dotProduct_mulVec_nonneg _)
    ⟨i, Finset.mem_univ _, (h i).2.dotProduct_mulVec_pos (Function.ne_iff.2 ⟨t, hi⟩)⟩

end

theorem sum_prod_eq_of_finset_lem_19 {k κ : Type} [Field k] {m : Type} [Fintype m] [DecidableEq m] {r : ℕ}
    {E : ℚ → k}
    {θ : auxDef_12653 m → k} (h : AuxNs2352 r E θ) (s : Finset κ) (t : κ → ℚ) :
    E (∑ i ∈ s, t i) = ∏ i ∈ s, E (t i) := by
  have h0 : E 0 = 1 := by
    have := h.add 0 1
    rw [zero_add, h.one] at this
    linear_combination this
  classical
  induction s using Finset.induction_on with
  | empty => simpa
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, h.add, ih]

theorem sum_iff_lem_2 (a b : auxDef_12653 (Σ i, n i)) (x : ∀ i, auxDef_12653 (n i)) :
    (∀ i, linearMapDef_21 i (auxDef_7158 x) = x i) ∧
    (auxDef_7158 fun i => linearMapDef_21 i a) = a ∧ auxDef_2073 a b = ∑ i,
      auxDef_2073 (linearMapDef_21 i a) (linearMapDef_21 i b) ∧
      (a ∈ auxDef_6338 _ ↔ ∀ i, linearMapDef_21 i a ∈ auxDef_6338 _) := by
  refine ⟨fun _ => rfl, rfl, ?_, ?_⟩
  · simp only [auxDef_2073, sum_eq_lem_952, ← Finset.sum_sub_distrib]
    rfl
  · simp only [auxDef_6338, AddSubgroup.mem_prod, AddSubgroup.mem_pi, Set.mem_univ,
      true_imp_iff,
      Sigma.forall, forall_and]
    rfl

theorem sum_eq_lem_471 (a b : auxDef_12653 (Σ i, n i)) :
    auxDef_2073 a b = ∑ i, auxDef_2073 (linearMapDef_21 i a) (linearMapDef_21 i b) :=
  (sum_iff_lem_2 a b 0).2.2.1

theorem aux_iff_lem_824 {a : auxDef_12653 (Σ i, n i)} :
    a ∈ auxDef_6338 _ ↔ ∀ i, linearMapDef_21 i a ∈ auxDef_6338 _ :=
  (sum_iff_lem_2 a a 0).2.2.2

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] in
theorem aux_eq_lem_10814 {a b : auxDef_12653 (Σ i, n i)} (h : ∀ i, linearMapDef_21 i a = linearMapDef_21 i b) :
    a = b :=
  congrArg auxDef_7158 (funext h)

def linearMapDef_40 (U : ∀ i, auxDef_12653 (n i) →ₗ[ℚ] auxDef_12653 (n i)) :
    auxDef_12653 (Σ i, n i) →ₗ[ℚ] auxDef_12653 (Σ i, n i) where
  toFun a := auxDef_7158 fun i => U i (linearMapDef_21 i a)
  map_add' a b := aux_eq_lem_10814 fun i => by
    rw [map_add]; exact (U i ∘ₗ linearMapDef_21 i).map_add a b
  map_smul' c a := aux_eq_lem_10814 fun i => by
    rw [map_smul]; exact (U i ∘ₗ linearMapDef_21 i).map_smul c a

noncomputable def complexDef_274 {m : Type} [Fintype m] [DecidableEq m] (Ω : Matrix m m ℂ) :
    auxDef_12653 m →+ m → ℂ :=
  AddMonoidHom.mk' (fun a => matrixComplexDef_131 Ω (aux_sym_10426 a)) fun a b => by
    rw [← aux_eq_lem_8354]
    congr 1
    ext <;> simp [aux_sym_10426]

end aux_sym_4781.AuxNs5210

section

open aux_sym_4781.AuxNs92
namespace aux_sym_4781.AuxNs5210

open Matrix
section
variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {r l : ℕ} {E : ℚ →
    k} {θ : auxDef_12653 n → k}
  {L : AddSubgroup (auxDef_12653 n)} {R : Finset (auxDef_12653 n)}

theorem aux_eq_lem_12008 (h : AuxNs2352 r E θ) : E 0 = 1 := by
  simpa [h.add, h.one] using (h.add 1 0).symm

theorem aux_eq_lem_16282 (h : AuxNs2352 r E θ) (m : ℕ) (t : ℚ) :
    E (m * t) = E t ^ m := by
  induction m with
  | zero => simpa using aux_eq_lem_12008 h
  | succ m ih => rw [Nat.cast_succ, add_one_mul, h.add, ih, pow_succ]

theorem aux_eq_lem_11302 (h : AuxNs2352 r E θ) (z : ℤ) : E (2 * z) = 1 := by
  have e : ∀ m : ℕ, E (2 * m) = 1 := fun m => by
    have := aux_eq_lem_16282 h (2 * m) 1
    rw [h.one, pow_mul] at this
    simpa using this
  obtain ⟨m, rfl | rfl⟩ := z.eq_nat_or_neg
  · exact e m
  · have := h.add (2 * (-m : ℤ)) (2 * m)
    rw [e, mul_one] at this
    rw [← this, ← aux_eq_lem_12008 h]
    congr 1
    push_cast
    ring

theorem of_ring_hom_lem_173 (h : AuxNs2352 r E θ) {k' : Type} [Field k'] (g : k →+* k') :
    AuxNs2352 r (fun t => g (E t)) fun a => g (θ a) :=
  AuxNs2352.aux_lem_51 (f := RingHom.id k) (fun _ _ e => e) g one_ne_zero (by simpa using h)

theorem aux_eq_lem_16409 (m : ℕ) (x : auxDef_12653 n) :
    (m • x).1 ⬝ᵥ (m • x).2 = m ^ 2 * (x.1 ⬝ᵥ x.2) := by
  simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul]
  simp only [nsmul_eq_mul]
  ring

theorem aux_eq_lem_14413 {m : ℕ} (hm : m ≠ 0) (a : auxDef_12653 n) : ∃ b, a = m • b :=
    ⟨(m : ℚ)⁻¹ • a, by
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 hm)]⟩

theorem eq_of_linear_map_lem_13 (h : AuxNs2352 r E θ) {U : auxDef_12653 n →ₗ[ℚ] auxDef_12653 n}
    {m : ℕ} (hm : m ≠ 0)
    (hU : ∀ a, (2 * m ^ 2) • a ∈ auxDef_6338 n → U a - a ∈ auxDef_6338 n) {a : auxDef_12653 n}
      (ha : m • a ∈ auxDef_6338 n) :
    ∃ y ∈ auxDef_6338 n, U a = a + y ∧ E (y.1 ⬝ᵥ y.2 + auxDef_2073 a y) = 1 := by
  obtain ⟨b, rfl⟩ := aux_eq_lem_14413 (m := 2 * m) (by positivity) a
  have hμ := hU b (by rwa [smul_smul, show m * (2 * m) = 2 * m ^ 2 by ring] at ha)
  obtain ⟨s, t, e1, e2⟩ := aux_eq_lem_5918 ha hμ
  refine ⟨_, nsmul_mem hμ (2 * m), by rw [smul_sub, add_sub_cancel, map_nsmul], ?_⟩
  generalize (2 * m) • b = a at e1
  rw [← aux_eq_lem_11302 h (2 * m ^ 2 * t + s), aux_eq_lem_16409, e2]
  congr 1
  simp only [aux_eq_lem_12395, map_nsmul, LinearMap.smul_apply] at e1 ⊢
  simp only [nsmul_eq_mul] at e1 ⊢
  push_cast
  linear_combination 2 * e1

end

theorem norm_eq_of_prime_lem_2 {p D : ℕ} [Fact p.Prime] (h : ¬ p ∣ D) :
    ‖(D : PadicAlgCl p)‖ = 1 :=
  le_antisymm (IsUltrametricDist.norm_natCast_le_one _ D) (not_lt.1 fun l =>
    h (AuxNs43.norm_iff_lem_4.1 l))

end aux_sym_4781.AuxNs5210

end

section

open aux_sym_4781.AuxNs3047 aux_sym_4781.AuxNs92
namespace aux_sym_4781.AuxNs5210.AuxNs446

open Matrix Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {Ω H : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (Fin g → ℂ)} {σ : RingAut ℂ}
    {M : intermediateFieldDef_80}
  {e : auxDef_6726 →+* ℂ} {A : Type} [AddCommGroup A] {K : AddSubgroup (auxDef_5114 (Fin g))}
  {G : AddSubgroup ((Fin g → ℂ) × auxDef_5114 (Fin g))}
section
variable {W : Type} [AddCommGroup W] {β : W →ₗ[ℤ] W →ₗ[ℤ] ℤ}

structure AuxNs1307 (β : W →ₗ[ℤ] W →ₗ[ℤ] ℤ) {κ : Type} [Fintype κ] [DecidableEq κ]
    (e f : κ → W) (d : κ → ℕ) : Prop where
  pos : ∀ i, d i ≠ 0
  aux_sym_2758 : ∀ i j, β (e i) (e j) = 0
  aux_sym_5926 : ∀ i j, β (f i) (f j) = 0
  aux_sym_2110 : ∀ i j, β (e i) (f j) = if i = j then (d i : ℤ) else 0
  dec : ∀ w, ∃ (a b : κ → ℤ) (u : W), w = ∑ i, a i • e i + ∑ i, b i • f i + u ∧
    ∀ j, β u (e j) = 0 ∧ β u (f j) = 0

variable {κ : Type} [Fintype κ] [DecidableEq κ] {e f : κ → W} {d : κ → ℕ}

theorem AuxNs1307.aux_lem_131 (alt : ∀ u v, β u v = -β v u) (nd : ∀ u,
    (∀ v, β u v = 0) → u = 0)
    (G : AuxNs1307 β e f d) {w : W} (aux_sym_6643 : w ≠ 0) (hw : ∀ j, β w (e j) = 0 ∧
      β w (f j) = 0) :
    ∃ (e' f' : Option κ → W) (d' : Option κ → ℕ), AuxNs1307 β e' f' d' := by
  classical
  let C : W → Prop := fun u => ∀ j, β u (e j) = 0 ∧ β u (f j) = 0
  have ex : ∃ n : ℕ, n ≠ 0 ∧ ∃ x y, C x ∧ C y ∧ β x y = n := by
    obtain ⟨y, hy⟩ := not_forall.1 (mt (nd w) aux_sym_6643)
    obtain ⟨a, b, u, rfl, hu⟩ := G.dec y
    replace hy : β w u ≠ 0 := by simpa [hw] using hy
    refine ⟨(β w u).natAbs, by simpa using hy, ?_⟩
    rcases Int.natAbs_eq (β w u) with c | c
    · exact ⟨w, u, hw, hu, c⟩
    · exact ⟨u, w, hu, hw, by rw [alt]; omega⟩
  obtain ⟨n0, x, y, hx, hy, aux_sym_797⟩ := Nat.find_spec ex
  have aux_sym_6281 : ∀ x y, C x → C y → 0 ≤ β x y → β x y < Nat.find ex → β x y = 0 := fun x y a b c l =>
    by_contra fun k => Nat.find_min ex (m := (β x y).toNat) (by omega)
      ⟨by omega, x, y, a, b, by omega⟩
  generalize Nat.find ex = n at *
  have z0 : ∀ u, β u u = 0 := fun u => by have := alt u u; omega
  have aux_sym_2220 : ∀ {v}, C v → ∀ j, β (e j) v = 0 ∧ β (f j) v = 0 := fun h j => by
    rw [alt (e j), alt (f j)]; simp [h j]
  have aux_sym_6682 : ∀ {u v} (q : ℤ), C u → C v → C (u - q • v) := fun q a b j => by simp [a j, b j]
  have n1 : (0 : ℤ) < n := by omega
  refine ⟨(·.elim x e), (·.elim y f), (·.elim n d), ?_, ?_, ?_, ?_, fun w => ?_⟩
  · rintro (_ | i)
    exacts [n0, G.pos i]
  · rintro (_ | i) (_ | j) <;> simp [z0, hx _, aux_sym_2220 hx, G.aux_sym_2758]
  · rintro (_ | i) (_ | j) <;> simp [z0, hy _, aux_sym_2220 hy, G.aux_sym_5926]
  · rintro (_ | i) (_ | j) <;> simp [aux_sym_797, hx _, aux_sym_2220 hy, G.aux_sym_2110]
  · obtain ⟨a, b, u, rfl, hu⟩ := G.dec w
    have e1 : β (u - (β u y / n) • x) y = β u y % n := by simp [aux_sym_797, Int.emod_def, mul_comm]
    have e2 : β x (u - (β x u / n) • y) = β x u % n := by simp [aux_sym_797, Int.emod_def, mul_comm]
    have aux_sym_5336 := aux_sym_6281 _ _ (aux_sym_6682 _ hu hx) hy (e1 ▸ Int.emod_nonneg _ n1.ne') (e1 ▸ Int.emod_lt_of_pos _ n1)
    have aux_sym_5555 := aux_sym_6281 _ _ hx (aux_sym_6682 _ hu hy) (e2 ▸ Int.emod_nonneg _ n1.ne') (e2 ▸ Int.emod_lt_of_pos _ n1)
    refine ⟨(·.elim (β u y / n) a), (·.elim (β x u / n) b), u - (β u y / n) • x - (β x u / n) • y,
      by simp only [Fintype.sum_option, Option.elim]; abel, ?_⟩
    rintro (_ | j)
    · constructor
      · rw [alt, neg_eq_zero]; simpa [z0] using aux_sym_5555
      · simpa [z0] using aux_sym_5336
    · exact aux_sym_6682 _ (aux_sym_6682 _ hu hx) hy j

theorem AuxNs1307.lin_indep_lem (h_step_46013 : ∀ u v,
    β u v = -β v u) (G : AuxNs1307 β e f d) :
    LinearIndependent ℤ (Sum.elim e f) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  rw [Fintype.sum_sum_type] at ha
  rcases i with i | i
  · simpa [LinearMap.sum_apply, G.aux_sym_5926, G.aux_sym_2110, G.pos] using congrArg (fun v => β v (f i)) ha
  · simpa [G.aux_sym_2758, G.aux_sym_2110, G.pos] using congrArg (β (e i)) ha

theorem sum_ne_zero_of_finrank_lem_2 [Module.Finite ℤ W] [Module.Free ℤ W] (alt : ∀ u v,
    β u v = -β v u)
    (nd : ∀ u, (∀ v, β u v = 0) → u = 0) (hc : Module.finrank ℤ W = 2 * g) :
    ∃ (e f : Fin g → W) (d : Fin g → ℕ), (∀ i, d i ≠ 0) ∧ (∀ i j, β (e i) (e j) = 0) ∧
      (∀ i j, β (f i) (f j) = 0) ∧ (∀ i j, β (e i) (f j) = if i = j then (d i : ℤ) else 0) ∧
      ∀ w, ∃ a b : Fin g → ℤ, w = ∑ i, a i • e i + ∑ i, b i • f i := by
  obtain ⟨κ, _, _, e, f, d, G, full⟩ : ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ)
      (e f : κ → W) (d : κ → ℕ), AuxNs1307 β e f d ∧
        ∀ w, (∀ j, β w (e j) = 0 ∧ β w (f j) = 0) → w = 0 := by
    by_contra! h
    have key : ∀ n : ℕ, ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (e f : κ → W)
        (d : κ → ℕ), AuxNs1307 β e f d ∧ n ≤ Fintype.card κ := fun n => by
      induction n with
      | zero => exact ⟨Empty, inferInstance, inferInstance, Empty.elim, Empty.elim, Empty.elim,
          ⟨fun i => i.elim, fun i => i.elim, fun i => i.elim, fun i => i.elim,
            fun w => ⟨0, 0, w, by simp, fun i => i.elim⟩⟩, Nat.zero_le _⟩
      | succ n ih =>
        obtain ⟨κ, _, _, e, f, s, G, hn⟩ := ih
        obtain ⟨w, hw, aux_sym_6643⟩ := h κ _ _ e f s G
        obtain ⟨e', f', s', G'⟩ := G.aux_lem_131 alt nd aux_sym_6643 hw
        exact ⟨_, inferInstance, inferInstance, e', f', s', G', by simpa using hn⟩
    obtain ⟨κ, _, _, e, f, s, G, hn⟩ := key (Module.finrank ℤ W + 1)
    have := (G.lin_indep_lem alt).fintype_card_le_finrank
    rw [Fintype.card_sum] at this
    omega
  have sp : ∀ w, ∃ a b : κ → ℤ, w = ∑ i, a i • e i + ∑ i, b i • f i := fun w => by
    obtain ⟨a, b, u, rfl, hu⟩ := G.dec w
    exact ⟨a, b, by rw [full u hu, add_zero]⟩
  have hk : Fintype.card κ = g := by
    have := Module.finrank_eq_card_basis (Module.Basis.mk (G.lin_indep_lem alt) fun w _ => by
      obtain ⟨a, b, rfl⟩ := sp w
      exact add_mem (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨.inl i, rfl⟩)) (Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inr i, rfl⟩)))
    rw [Fintype.card_sum] at this
    omega
  let ε := (Fintype.equivFinOfCardEq hk).symm
  refine ⟨e ∘ ε, f ∘ ε, d ∘ ε, fun i => G.pos _, fun i j => G.aux_sym_2758 _ _, fun i j => G.aux_sym_5926 _ _,
    fun i j => by simp [G.aux_sym_2110], fun w => ?_⟩
  obtain ⟨a, b, rfl⟩ := sp w
  exact ⟨a ∘ ε, b ∘ ε, by rw [← ε.sum_comp, ← ε.sum_comp]; rfl⟩

end

theorem matrix_det_ne_zero_lem_43 (k : submoduleComplexDef_20 Λ) (h : H.PosDef) (h₁ : ∀ l ∈ Λ,
    ∀ l' ∈ Λ, ∃ n : ℤ, (matrixComplexDef_46 H l l').im = n) :
    ∃ (Ω N : Matrix (Fin g) (Fin g) ℂ) (m : ℕ) (x : ℝ), AuxNs628 Ω ∧ N.det ≠ 0 ∧ m ≠ 0 ∧
      (∀ a, N *ᵥ matrixComplexDef_131 Ω a ∈ Λ → a ∈ auxDef_12532 g) ∧ (∀ a ∈ auxDef_12532 g,
        N *ᵥ matrixComplexDef_131 Ω (m • a) ∈ Λ) ∧
      (∀ a b, auxDef_850 a b = x * (matrixComplexDef_46 H (N *ᵥ matrixComplexDef_131 Ω a)
        (N *ᵥ matrixComplexDef_131 Ω b)).im) ∧
      ((∀ p : ℕ, p.Prime → ∀ l ∈ Λ, (∀ l' ∈ Λ, ∃ n : ℤ, (matrixComplexDef_46 H l l').im = p * n) →
        ∃ l' ∈ Λ, l = p • l') → m = 1 ∧ x = 1) := by
  classical
  let L := AddSubgroup.toIntSubmodule Λ
  have : DiscreteTopology L := k.1
  have : IsZLattice ℝ L := ⟨k.2⟩
  let E : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun z y => (matrixComplexDef_46 H z y).im)
    (fun _ _ _ => by simp [matrixComplexDef_46, mulVec_add]) (fun _ _ _ => by
      simp [matrixComplexDef_46, mulVec_smul])
    (fun _ _ _ => by simp [matrixComplexDef_46]) (fun _ _ _ => by simp [matrixComplexDef_46])
  have hE : ∀ z y, (matrixComplexDef_46 H z y).im = E z y := fun _ _ => rfl
  have alt : ∀ z y, E z y = -E y z := fun z y => by
    have : matrixComplexDef_46 H z y = star (matrixComplexDef_46 H y z) := by
      simp only [matrixComplexDef_46]
      rw [← star_dotProduct_star, star_star, star_mulVec, ← dotProduct_mulVec, h.1.eq]
    rw [← hE, ← hE, this]; simp
  choose B hB using fun x y : L => h₁ x x.2 y y.2
  simp only [hE] at hB ⊢
  let β : L →ₗ[ℤ] L →ₗ[ℤ] ℤ := LinearMap.mk₂ ℤ B
    (fun _ _ _ => Int.cast_injective (α := ℝ) (by simp [← hB]))
    (fun _ _ _ => Int.cast_injective (α := ℝ) (by simp [← hB, -zsmul_eq_mul]; simp))
    (fun _ _ _ => Int.cast_injective (α := ℝ) (by simp [← hB]))
    (fun _ _ _ => Int.cast_injective (α := ℝ) (by simp [← hB, -zsmul_eq_mul]; simp))
  replace hB : ∀ x y : L, E x y = β x y := hB
  obtain ⟨e, f, d, d0, aux_sym_2758, aux_sym_5926, aux_sym_2110, sp⟩ := sum_ne_zero_of_finrank_lem_2 (g := g) (β := β)
    (fun u v => Int.cast_injective (α := ℝ) (by rw [Int.cast_neg, ← hB, ← hB, alt])) (fun u hu => by
      have h1 : E u = 0 := LinearMap.ext_on k.2 fun y hy => by
        simpa [hu] using hB u ⟨y, hy⟩
      apply Subtype.ext
      by_contra h0
      have h2 := h.dotProduct_mulVec_pos h0
      have h3 : (matrixComplexDef_46 H u (Complex.I • u.1)).im = 0 := LinearMap.congr_fun h1 _
      simp only [matrixComplexDef_46, star_smul, smul_dotProduct] at h3
      exact (Complex.pos_iff.1 h2).1.ne' (by simpa using h3))
    (by rw [ZLattice.rank ℝ, Module.finrank_pi_fintype]; simp [mul_comm])
  have d1 : ∀ i, (d i : ℝ) ≠ 0 := fun i => Nat.cast_ne_zero.2 (d0 i)
  let x : Fin g → Fin g → ℂ := fun i => e i
  let y : Fin g → Fin g → ℂ := fun i => (d i : ℝ)⁻¹ • (f i).1
  have aux_sym_4166 : ∀ i j, E (x i) (x j) = 0 := fun i j => by simp [x, hB, aux_sym_2758]
  have aux_sym_6666 : ∀ i j, E (y i) (y j) = 0 := fun i j => by simp [y, hB, aux_sym_5926]
  have aux_sym_797 : ∀ i j, E (x i) (y j) = if i = j then 1 else 0 := fun i j => by
    simp only [x, y, map_smul, hB, aux_sym_2110]
    split_ifs with c <;> simp [c, d1]
  have yx : ∀ i j, E (y i) (x j) = if j = i then -1 else 0 := fun i j => by
    rw [alt, aux_sym_797]; split_ifs <;> simp
  have gram : ∀ (x y : Fin g → Fin g → ℂ) i j, (((of y)ᵀᴴ * H * (of x)ᵀ) i j).im = E (x j) (y i) :=
    fun x y i j => by
      rw [← hE, Matrix.mul_assoc]
      simp [matrixComplexDef_46, mul_apply, dotProduct, mulVec]
  obtain ⟨n0, sg⟩ := det_ne_zero_of_matrix_complex_lem (N := (of y)ᵀ) (E := (of x)ᵀ) h one_pos
    (fun i j => by rw [gram, aux_sym_6666]) (fun i j => by rw [gram, aux_sym_4166])
    (fun i j => by rw [gram, aux_sym_797]; simp only [eq_comm])
  have aux_sym_3900 := mul_nonsing_inv_cancel_left _ (of x)ᵀ n0.isUnit
  generalize (of y)ᵀ⁻¹ * (of x)ᵀ = Ω at sg aux_sym_3900
  have col : ∀ (x : Fin g → Fin g → ℂ) (a : Fin g → ℝ), (of x)ᵀ *ᵥ complexDef_592 a = ∑ i,
    a i • x i :=
    fun x a => by
      ext i
      simp [mulVec, dotProduct, complexDef_592, mul_comm]
  have pl : ∀ a, (of y)ᵀ *ᵥ matrixComplexDef_131 Ω a = ∑ i, a.1 i • x i + ∑ i, a.2 i • y i := fun a => by
    rw [matrixComplexDef_131, mulVec_add, mulVec_mulVec, aux_sym_3900, col, col]
  have aux_sym_6224 : Function.Injective (of y)ᵀ.mulVec := mulVec_injective_iff_isUnit.2
    ((isUnit_iff_isUnit_det _).2 n0.isUnit)
  refine ⟨Ω, (of y)ᵀ, ∏ i, d i, 1, sg, n0, Finset.prod_ne_zero_iff.2 fun i _ => d0 i,
    fun a ha => ?_, fun a ha => ?_, fun a b => ?_, fun u => ⟨Finset.prod_eq_one fun i _ => ?_, rfl⟩⟩
  · obtain ⟨s, t, aux_sym_6589⟩ := sp ⟨_, ha⟩
    have : (of y)ᵀ *ᵥ matrixComplexDef_131 Ω a = (of y)ᵀ *ᵥ matrixComplexDef_131 Ω (aux_sym_1429 (s, fun i =>
      t i * d i)) := by
      refine (congrArg Subtype.val aux_sym_6589).trans ?_
      rw [pl]
      simp [aux_sym_1429, x, y, smul_smul, d1, Int.cast_smul_eq_zsmul]
    rw [aux_eq_lem_12204 sg (aux_sym_6224 this)]
    exact AddSubgroup.subset_closure ⟨_, rfl⟩
  · induction ha using AddSubgroup.closure_induction with
    | mem a ha =>
      obtain ⟨l, rfl⟩ := ha
      rw [pl]
      refine add_mem (sum_mem fun i _ => ?_) (sum_mem fun i _ => ?_)
      · convert Λ.zsmul_mem (e i).2 ((∏ i, d i : ℕ) * l.1 i) using 1
        rw [← Int.cast_smul_eq_zsmul ℝ]
        simp [aux_sym_1429, x]
      · obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
        convert Λ.zsmul_mem (f i).2 (c * l.2 i) using 1
        rw [← Int.cast_smul_eq_zsmul ℝ, hc, smul_smul]
        congr 1
        have := d1 i
        simp [aux_sym_1429]
        field_simp
    | zero => rw [smul_zero, pl]; simp
    | add a b _ _ ha hb => rw [smul_add, aux_eq_lem_8354, mulVec_add]; exact add_mem ha hb
    | neg a _ ha =>
      rw [smul_neg, aux_eq_lem_2546, mulVec_neg]; exact neg_mem ha
  · simp [pl, auxDef_850, LinearMap.sum_apply, aux_sym_4166, aux_sym_6666, aux_sym_797, yx, dotProduct, mul_comm,
      sub_eq_add_neg]
  · by_contra c
    obtain ⟨p, hp, q, hq⟩ := Nat.exists_prime_and_dvd c
    obtain ⟨l, hl, k⟩ := u p hp _ (e i).2 fun l hl => by
      obtain ⟨s, t, aux_sym_6589⟩ := sp ⟨l, hl⟩
      refine ⟨q * t i, (hB (e i) ⟨l, hl⟩).trans ?_⟩
      simp [aux_sym_6589, aux_sym_2758, aux_sym_2110, hq]
      ring
    obtain ⟨s, t, aux_sym_6589⟩ := sp ⟨l, hl⟩
    have := aux_sym_2110 i i
    rw [show e i = p • ⟨l, hl⟩ from Subtype.ext k, aux_sym_6589] at this
    replace this : (p * s i - 1 : ℤ) * d i = 0 := by
      simp [LinearMap.sum_apply, aux_sym_5926, aux_sym_2110] at this
      linear_combination this
    exact hp.not_dvd_one (Int.natCast_dvd_natCast.1 ⟨s i, (sub_eq_zero.1 ((mul_eq_zero.1
      this).resolve_right (Nat.cast_ne_zero.2 (d0 i)))).symm⟩)

end aux_sym_4781.AuxNs5210.AuxNs446

end

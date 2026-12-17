module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace14
public import Proofs.MvPolynomial.MvpolyPolyMatrix48

@[expose] public section

noncomputable section

namespace aux_sym_5167.V.AuxStruct13
variable {K F : Type} [Field K] [Field F] (z : aux_sym_5167.V.AuxStruct13 K F)

theorem aux_sym_6400 {u : K} (hu : u ∈ z.A) : z.val u = z.φ ⟨u, hu⟩ := by
  simp [aux_sym_5167.V.AuxStruct13.val, hu]

theorem aux_sym_290 : z.val 0 = 0 := by
  rw [z.aux_sym_6400 z.A.zero_mem]
  exact map_zero z.φ

theorem aux_lem_319 : z.val 1 = 1 := by
  rw [z.aux_sym_6400 z.A.one_mem]
  exact map_one z.φ

theorem aux_eq_lem_4 (n : ℕ) : z.val (n : K) = n := by
  rw [z.aux_sym_6400 (natCast_mem z.A n)]
  exact (congrArg z.φ (Subtype.ext (by simp))).trans (map_natCast z.φ n)

theorem aux_eq_lem_60 (n : ℤ) : z.val (n : K) = n := by
  rw [z.aux_sym_6400 (intCast_mem z.A n)]
  exact (congrArg z.φ (Subtype.ext (by simp))).trans (map_intCast z.φ n)

theorem aux_lem_530 {u v : K} (hu : u ∈ z.A) (aux_sym_6589 : v ∈ z.A) : z.val (u + v) = z.val u + z.val v := by
  rw [z.aux_sym_6400 hu, z.aux_sym_6400 aux_sym_6589, z.aux_sym_6400 (z.A.add_mem hu aux_sym_6589), ← map_add]
  rfl

theorem aux_lem_585 {u v : K} (hu : u ∈ z.A) (aux_sym_6589 : v ∈ z.A) : z.val (u * v) = z.val u * z.val v := by
  rw [z.aux_sym_6400 hu, z.aux_sym_6400 aux_sym_6589, z.aux_sym_6400 (z.A.mul_mem hu aux_sym_6589), ← map_mul]
  rfl

theorem aux_lem_531 {u : K} (hu : u ∈ z.A) (n : ℕ) : z.val (u ^ n) = z.val u ^ n := by
  rw [z.aux_sym_6400 hu, z.aux_sym_6400 (pow_mem hu n), ← map_pow]
  rfl

end aux_sym_5167.V.AuxStruct13

namespace AuxNs3019.AuxNs4389.aux_sym_7037.AuxNs3499
open MvPolynomial aux_sym_5167.V.aux_sym_7037

theorem sum_le_of_finset_lem_100 {F ι : Type} [Field F] {v : AbsoluteValue F ℝ}
    (aux_sym_6589 : IsNonarchimedean v) (s : Finset ι) (f : ι → F) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i ∈ s, v (f i) ≤ C) : v (∑ i ∈ s, f i) ≤ C :=
  Finset.sum_induction f (fun x => v x ≤ C) (fun a b ha hb => (aux_sym_6589 a b).trans (max_le ha hb))
    (by simpa using hC) h

theorem aux_le_lem_8665 {F : Type} [Field F] (v : AbsoluteValue F ℝ) (c : ℤ) :
    v (c : F) ≤ c.natAbs ∧ (IsNonarchimedean v → v (c : F) ≤ 1) := by
  refine ⟨?_, fun aux_sym_6589 => aux_sym_6589.apply_intCast_le_one (by simp) (map_one v) (fun a => map_neg_eq_map v a)⟩
  rw [← v.apply_natAbs_eq]
  exact v.apply_nat_le_self _

theorem aeval_le_of_mvpoly_lem_17 {F σ : Type} [Field F] (v : AbsoluteValue F ℝ) {P : MvPolynomial σ ℤ}
    {g : ℕ} (hP : aux_sym_388 g P) (x : σ → F) {N : ℝ} (hN : 1 ≤ N) (hx : ∀ i, v (x i) ≤ N) :
    v (aeval x P) ≤ 2 ^ g * N ^ g ∧ (IsNonarchimedean v → v (aeval x P) ≤ N ^ g) := by
  have aux_sym_6804 : (0 : ℝ) ≤ N := zero_le_one.trans hN
  have hmono : ∀ a ∈ P.support, v (a.prod fun i k => x i ^ k) ≤ N ^ g := by
    intro a ha
    rw [Finsupp.prod, map_prod]
    calc ∏ i ∈ a.support, v (x i ^ a i) ≤ ∏ i ∈ a.support, N ^ a i :=
          Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => by
            rw [map_pow]; exact pow_le_pow_left₀ (by positivity) (hx i) _
      _ = N ^ (∑ i ∈ a.support, a i) := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ N ^ g := pow_le_pow_right₀ hN ((le_totalDegree ha).trans hP.1)
  have h_step_12338 : ∀ a ∈ P.support,
      v (aeval x (monomial a (P.coeff a))) ≤ (P.coeff a).natAbs * N ^ g ∧
        (IsNonarchimedean v → v (aeval x (monomial a (P.coeff a))) ≤ N ^ g) := by
    intro a ha
    rw [aeval_monomial, map_mul, algebraMap_int_eq, eq_intCast]
    have hc := aux_le_lem_8665 v (P.coeff a)
    refine ⟨mul_le_mul hc.1 (hmono a ha) (by positivity) (by positivity), fun aux_sym_6589 => ?_⟩
    calc v (P.coeff a : F) * v (a.prod fun i k => x i ^ k) ≤ 1 * N ^ g :=
          mul_le_mul (hc.2 aux_sym_6589) (hmono a ha) (by positivity) zero_le_one
      _ = N ^ g := one_mul _
  have hsum : aeval x P = ∑ a ∈ P.support, aeval x (monomial a (P.coeff a)) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
  rw [hsum]
  refine ⟨?_, fun aux_sym_6589 =>
    sum_le_of_finset_lem_100 aux_sym_6589 _ _ (by positivity) fun a ha => (h_step_12338 a ha).2 aux_sym_6589⟩
  calc v (∑ a ∈ P.support, aeval x (monomial a (P.coeff a)))
      ≤ ∑ a ∈ P.support, v (aeval x (monomial a (P.coeff a))) := v.sum_le _ _
    _ ≤ ∑ a ∈ P.support, ((P.coeff a).natAbs : ℝ) * N ^ g :=
        Finset.sum_le_sum fun a ha => (h_step_12338 a ha).1
    _ = ((∑ a ∈ P.support, (P.coeff a).natAbs : ℕ) : ℝ) * N ^ g := by
        push_cast; rw [Finset.sum_mul]
    _ ≤ 2 ^ g * N ^ g := by
        gcongr
        exact_mod_cast hP.2

theorem aux_sym_10227 {K F σ : Type} [Field K] [Field F] (φ : aux_sym_5167.V.AuxStruct13 K F) (x : σ → K)
    (hx : ∀ i, x i ∈ φ.A) (P : MvPolynomial σ ℤ) :
    aeval x P ∈ φ.A ∧ φ.val (aeval x P) = aeval (fun i => φ.val (x i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have h : aeval x (C a) = ((a : K)) := by simp
    have h' : aeval (fun i => φ.val (x i)) (C a) = ((a : F)) := by simp
    rw [h, h']
    refine ⟨intCast_mem φ.A a, ?_⟩
    rw [φ.aux_sym_6400 (intCast_mem φ.A a)]
    exact (congrArg φ.φ (Subtype.ext (by simp))).trans (map_intCast φ.φ a)
  | add p q hp hq =>
    obtain ⟨hp1, hp2⟩ := hp
    obtain ⟨aux_sym_1386, aux_sym_5010⟩ := hq
    rw [map_add, map_add, ← hp2, ← aux_sym_5010]
    refine ⟨φ.A.add_mem hp1 aux_sym_1386, ?_⟩
    rw [φ.aux_sym_6400 (φ.A.add_mem hp1 aux_sym_1386), φ.aux_sym_6400 hp1, φ.aux_sym_6400 aux_sym_1386]
    exact map_add φ.φ ⟨_, hp1⟩ ⟨_, aux_sym_1386⟩
  | mul_X p i hp =>
    obtain ⟨hp1, hp2⟩ := hp
    rw [map_mul, map_mul, aeval_X, aeval_X, ← hp2]
    refine ⟨φ.A.mul_mem hp1 (hx i), ?_⟩
    rw [φ.aux_sym_6400 (φ.A.mul_mem hp1 (hx i)), φ.aux_sym_6400 hp1, φ.aux_sym_6400 (hx i)]
    exact map_mul φ.φ ⟨_, hp1⟩ ⟨_, hx i⟩

theorem sum_lem_4 {K F ι : Type} [Field K] [Field F] (φ : aux_sym_5167.V.AuxStruct13 K F) (s : Finset ι)
    (f : ι → K) (hf : ∀ i, f i ∈ φ.A) :
    (∑ i ∈ s, f i) ∈ φ.A ∧ φ.val (∑ i ∈ s, f i) = ∑ i ∈ s, φ.val (f i) := by
  simpa using aux_sym_10227 φ f hf (∑ i ∈ s, X i)

theorem det_eq_of_matrix_lem_29 {K F : Type} [Field K] [Field F] (φ : aux_sym_5167.V.AuxStruct13 K F) {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) (hM : ∀ i j, M i j ∈ φ.A) :
    M.det ∈ φ.A ∧ φ.val M.det = (Matrix.of fun i j => φ.val (M i j)).det := by
  let N : Matrix (Fin n) (Fin n) φ.A := Matrix.of fun i j => ⟨M i j, hM i j⟩
  have hN : M.det = φ.A.subtype N.det := by
    rw [RingHom.map_det]
    congr 1
  refine ⟨hN ▸ N.det.2, ?_⟩
  rw [φ.aux_sym_6400 (hN ▸ N.det.2)]
  have : (⟨M.det, hN ▸ N.det.2⟩ : φ.A) = N.det := Subtype.ext hN
  rw [this, RingHom.map_det]
  congr 1
  ext i j
  simp [N, φ.aux_sym_6400 (hM i j)]

theorem matrix_det_lem_39 {R : Type} [CommRing R] {n : ℕ} {κ : Type} [Fintype κ] (α : Fin n → κ → R)
    (V : κ → Fin n → R) :
    (Matrix.of fun i j => ∑ c, α i c * V c j).det =
      ∑ L : Fin n → κ, (∏ i, α i (L i)) * (Matrix.of fun i j => V (L i) j).det := by
  classical
  have h : (Matrix.of fun i j => ∑ c, α i c * V c j) = fun i => ∑ c, α i c • V c := by
    ext i j; simp [Finset.sum_apply]
  rw [h]
  have := (Matrix.detRowAlternating (R := R) (n := Fin n)).toMultilinearMap.map_sum
    (fun i c => α i c • V c)
  change Matrix.detRowAlternating _ = _
  rw [← AlternatingMap.coe_multilinearMap, this]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [MultilinearMap.map_smul_univ, smul_eq_mul]
  rfl

theorem matrix_det_le_lem_9 {F κ : Type} [Field F] [Fintype κ] (v : AbsoluteValue F ℝ) {n : ℕ}
    (α : Fin n → κ → F) (V : κ → Fin n → F) {A aux_sym_9930 : ℝ} (h_step_37854 : 0 ≤ A) (hA : ∀ i c, v (α i c) ≤ A)
    (aux_sym_7333 : 0 ≤ aux_sym_9930) (hM : ∀ L : Fin n → κ, v (Matrix.of fun i j => V (L i) j).det ≤ aux_sym_9930) :
    v (Matrix.of fun i j => ∑ c, α i c * V c j).det ≤ (Fintype.card κ : ℝ) ^ n * (A ^ n * aux_sym_9930) ∧
      (IsNonarchimedean v → v (Matrix.of fun i j => ∑ c, α i c * V c j).det ≤ A ^ n * aux_sym_9930) := by
  have h_step_12338 : ∀ L : Fin n → κ,
      v ((∏ i, α i (L i)) * (Matrix.of fun i j => V (L i) j).det) ≤ A ^ n * aux_sym_9930 := by
    intro L
    rw [map_mul, map_prod]
    refine mul_le_mul ?_ (hM L) (by positivity) (by positivity)
    calc ∏ i, v (α i (L i)) ≤ ∏ _i : Fin n, A :=
          Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => hA i _
      _ = A ^ n := by simp
  rw [matrix_det_lem_39]
  refine ⟨?_, fun aux_sym_6589 => sum_le_of_finset_lem_100 aux_sym_6589 _ _ (by positivity) fun L _ => h_step_12338 L⟩
  calc v (∑ L : Fin n → κ, (∏ i, α i (L i)) * (Matrix.of fun i j => V (L i) j).det)
      ≤ ∑ L : Fin n → κ, v ((∏ i, α i (L i)) * (Matrix.of fun i j => V (L i) j).det) :=
        v.sum_le _ _
    _ ≤ ∑ _L : Fin n → κ, A ^ n * aux_sym_9930 := Finset.sum_le_sum fun L _ => h_step_12338 L
    _ = (Fintype.card κ : ℝ) ^ n * (A ^ n * aux_sym_9930) := by simp

end AuxNs3019.AuxNs4389.aux_sym_7037.AuxNs3499

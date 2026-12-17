import Proofs.Matrix.MatrixSubgroupFinsetEq3

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10278.U
open Matrix aux_sym_6671.L
open W (aux_sym_1372 aux_sym_816 matrixDef_334 AuxNs5263 aux_sym_4831 aux_sym_995 aux_sym_5458 auxDef_194)
open N.A (aux_sym_6353 AuxStruct67 aux_sym_6424 Dual aux_sym_1473 aux_sym_1601 aux_sym_8744 aux_iff_lem_1007 le_of_submodule_lem_3 aux_lem_4307 aux_mem_lem_2727 aux_eq_lem_14344)
open N.aux_sym_10325 (aux_sym_4428 aux_decl_176 aux_sym_8863 aux_sym_3334 aux_sym_1750 aux_decl_511)
open scoped N.aux_sym_10325
variable {n : ℕ} {D : AuxStruct54} {x u : aux_sym_3583 D.n ℝ} {P : aux_sym_5527 D.n} {T : ℝ}

theorem aux_eq_lem_12651 (a b : aux_sym_3583 n ℤ) : ((a ⬝ᵥ b : ℤ) : ℝ) = aux_sym_3459 a ⬝ᵥ aux_sym_3459 b := by simp [dotProduct]
theorem row {F : aux_sym_3583 D.n ℝ →ₗ[ℝ] ℝ} {r : aux_sym_3583 D.n ℤ} (h : ∀ j, F (aux_sym_490 P j) = r j) (c : aux_sym_3583 D.n ℝ) : aux_sym_3459 r ⬝ᵥ c = F (aux_sym_7426 ℝ P *ᵥ c) := by
  simp only [sum_lem_37, map_sum, map_smul, h, dotProduct, aux_eq_lem_11203, smul_eq_mul, mul_comm]
theorem aux_decl_503 (m : x ∈ D.X) {ι : Type} [Fintype ι] {v : ι → aux_sym_3583 D.n ℝ} {A : ℝ} (h : ∀ j, 𝐐[D, x] (v j) (v j) ≤ A)
    (k : u ∈ Submodule.span ℝ (Set.range v)) : ∃ c : ι → ℤ,
      𝐐[D, x] (∑ j, (c j : ℝ) • v j - u) (∑ j, (c j : ℝ) • v j - u) ≤ Fintype.card ι ^ 2 * A := by
  obtain ⟨t, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 k
  refine ⟨fun j => ⌊t j⌋, ?_⟩
  rw [← Finset.sum_sub_distrib]
  refine (aux_sym_1771 m).card_sum_le_of_finset_lem_15 fun j _ => ?_
  rw [← sub_smul, aux_eq_lem_14344]
  exact (mul_le_of_le_one_left ((aux_sym_1771 m).aux_sym_4426 _) (by nlinarith [Int.floor_le (t j), Int.lt_floor_add_one (t j)])).trans (h j)
theorem aux_sym_7659.aux_sym_1352 (s : aux_sym_7659 D x P T) (h : 𝐐[D, x] u u ≤ T) (i : Fin D.n) {m : ℤ} (e : aux_sym_4428 D (aux_sym_490 P i) u = m) : |m| ≤ ⌈T⌉₊ := by
  have k := abs_le.2 (abs_le_of_sq_le_sq' (((aux_sym_1771 s.1).aux_sym_5119 _ _).trans (aux_lem_2302 s.2.1 (s.aux_sym_62 i) (h.trans_eq (pow_one T).symm)
    ((aux_sym_1771 s.1).aux_sym_4426 _))) (by linarith [s.2.1]))
  rw [e] at k
  exact_mod_cast k.trans (Nat.le_ceil T)

variable (D) in
def aux_sym_10459 (x : aux_sym_3583 D.n ℝ) (B : ℝ) {ι : Type} (A : ι → aux_sym_3583 D.n ℝ →ₗ[ℝ] aux_sym_3583 D.n ℝ) (v : Fin D.n → aux_sym_3583 D.n ℝ) : Prop :=
  (∀ j, v j ∈ aux_sym_1056 D.n ∧ 𝐐[D, x] (v j) (v j) ≤ B ∧ ∀ a, A a (v j) = 0) ∧
  (∀ u, (∀ a, A a u = 0) → u ∈ Submodule.span ℝ (Set.range v)) ∧ ((∀ u, (∀ a, A a u = 0) → aux_sym_4428 D u u = 0 → u = 0) →
    ∃ N : ℕ, 0 < N ∧ N ≤ B ∧ ∀ a : aux_sym_3583 D.n ℤ, ∃ b : aux_sym_3583 D.n ℤ, (∀ i, A i (aux_sym_3459 b) = 0) ∧
      ∀ u, (∀ i, A i u = 0) → aux_sym_4428 D ((N : ℝ) • aux_sym_3459 a - aux_sym_3459 b) u = 0)

theorem aux_lem_31893 (z : auxDef_961) (n : ℕ) : ∃ c : ℕ, ∀ (D : AuxStruct54) x P (T : ℝ) (ι : Type) (A : ι → aux_sym_3583 D.n ℝ →ₗ[ℝ] aux_sym_3583 D.n ℝ), D.n ≤ n → aux_sym_7659 D x P T →
    (∀ a i, A a (aux_sym_490 P i) ∈ aux_sym_1056 D.n ∧ 𝐐[D, x] (A a (aux_sym_490 P i)) (A a (aux_sym_490 P i)) ≤ T) → ∃ v, aux_sym_10459 D x (T ^ c) A v := by
  choose c z using z
  obtain ⟨c', hc⟩ := ((Set.finite_Iic n).image c).bddAbove
  refine ⟨n + n + (3 * c' + 3 * c' + 1), fun D x P T ι A l s h => ?_⟩
  have t := s.2.1
  have C := aux_sym_1771 s.1
  have b : (⌈T⌉₊ + 2 : ℝ) ^ c D.n ≤ T ^ (3 * c') := (pow_le_pow_left₀ (by positivity) (show _ ≤ T ^ 3 by
    nlinarith [Nat.ceil_lt_add_one (show 0 ≤ T by linarith), pow_le_pow_left₀ zero_le_two t 2]) _).trans
      ((pow_mul T 3 _).ge.trans (aux_sym_5684 t (Nat.mul_le_mul_left _ (hc ⟨_, l, rfl⟩))))
  choose r hr using fun a i j => aux_eq_lem_14256 (aux_mem_lem_1109 (P := P) i) (h a j).1
  choose K hK using fun i j => aux_eq_lem_14256 (aux_mem_lem_1109 (P := P) i) (aux_mem_lem_1109 (P := P) j)
  have aux_sym_5270 : ∀ c, (∀ q ∈ Set.range (Function.uncurry r), aux_sym_3459 q ⬝ᵥ c = 0) ↔ ∀ a, A a (aux_sym_7426 ℝ P *ᵥ c) = 0 := fun c => by
    rw [Set.forall_mem_range, Prod.forall]
    refine forall_congr' fun a => ?_
    simp only [Function.uncurry_apply_pair, fun i => row (F := aux_sym_4428 D (aux_sym_490 P i) ∘ₗ A a) (hr a i) c, LinearMap.comp_apply]
    exact ⟨fun k => C.aux_sym_115 (LinearMap.congr_fun ((aux_sym_490 P).ext (f₁ := (aux_sym_4428 D).flip _) (f₂ := 0) k)), fun k i => by rw [k, map_zero]⟩
  have aux_sym_5336 : ∀ c, (∀ q ∈ Set.range (Function.uncurry r), q ⬝ᵥ c = 0) ↔ ∀ a, A a (aux_sym_7426 ℝ P *ᵥ aux_sym_3459 c) = 0 := fun c => by
    simp only [← aux_sym_5270, ← aux_eq_lem_12651, Int.cast_eq_zero]
  have aux_sym_5555 : ∀ a b, a ⬝ᵥ of K *ᵥ b = 0 ↔ aux_sym_4428 D (aux_sym_7426 ℝ P *ᵥ aux_sym_3459 a) (aux_sym_7426 ℝ P *ᵥ aux_sym_3459 b) = 0 := fun a b => by
    rw [← Int.cast_eq_zero (α := ℝ), dotProduct_comm, aux_eq_lem_12651, row (P := P) (r := of K *ᵥ b) (F := (aux_sym_4428 D).flip (aux_sym_7426 ℝ P *ᵥ aux_sym_3459 b)) fun i =>
      (row (hK i) _).symm.trans (aux_eq_lem_12651 _ _).symm, LinearMap.flip_apply]
  have e : ∀ u, aux_sym_7426 ℝ P *ᵥ aux_sym_7426 ℝ P⁻¹ *ᵥ u = u := fun u => by rw [mulVec_mulVec, (aux_eq_lem_10532 P).1, one_mulVec]
  have e' : ∀ u, aux_sym_7426 ℝ P⁻¹ *ᵥ aux_sym_7426 ℝ P *ᵥ u = u := fun u => by rw [mulVec_mulVec, (aux_eq_lem_10532 P).2, one_mulVec]
  obtain ⟨v, v1, v2, v3⟩ := z D.n ⌈T⌉₊ (Set.range (Function.uncurry r)) (Set.forall_mem_range.2 fun p j =>
    s.aux_sym_1352 (h p.1 j).2 p.2 (hr p.1 p.2 j))
  have sp : ∀ u, (∀ a, A a u = 0) → u ∈ Submodule.span ℝ (Set.range fun j => aux_sym_7426 ℝ P *ᵥ aux_sym_3459 (v j)) := fun u k => by
    obtain ⟨t, q⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (v2 (aux_sym_7426 ℝ P⁻¹ *ᵥ u) ((aux_sym_5270 _).2 (by rwa [e])))
    exact (Submodule.mem_span_range_iff_exists_fun ℝ).2 ⟨t, by simpa only [e, mulVec_sum, mulVec_smul] using congrArg (aux_sym_7426 ℝ P *ᵥ ·) q⟩
  have or : ∀ w, (∀ j, w ⬝ᵥ of K *ᵥ v j = 0) → ∀ u, (∀ a, A a u = 0) → aux_sym_4428 D (aux_sym_7426 ℝ P *ᵥ aux_sym_3459 w) u = 0 := fun w q u k =>
    (Submodule.span_le (p := LinearMap.ker (aux_sym_4428 D _))).2 (Set.range_subset_iff.2 fun j => (aux_sym_5555 _ _).1 (q j)) (sp u k)
  refine ⟨_, fun j => ⟨aux_mem_lem_712 _ (aux_mem_lem_517 _), (aux_sym_2672 s.1 (P := P) fun i => aux_lem_2302 t ?_ (s.aux_sym_62 i) (C.aux_sym_4426 _)).trans
    (aux_lem_2302 t (aux_le_lem_10494 t (Nat.cast_nonneg _) (aux_le_lem_5953 l t)) le_rfl (by positivity)), (aux_sym_5336 _).1 (v1 j).2⟩, sp, fun nd => ?_⟩
  · rw [aux_eq_lem_498, e', aux_eq_lem_11203, ← sq_abs]
    exact aux_le_lem_10494 t (abs_nonneg _) (le_trans (by exact_mod_cast (v1 j).1 i) b)
  obtain ⟨N, n0, n1, q⟩ := v3 (of K) (fun i j => s.aux_sym_1352 (s.2.2 j) i (hK i j)) (Matrix.ext fun i j => Int.cast_injective (α := ℝ)
    ((hK j i).symm.trans ((C.symm _ _).trans (hK i j)))) fun w a o => aux_injective_lem_97 (by
      rw [← e' (aux_sym_3459 w), nd _ ((aux_sym_5336 w).1 a) (or w o _ ((aux_sym_5336 w).1 a)), mulVec_zero]
      exact (map_zero (aux_sym_1027 _)).symm)
  refine ⟨N, n0, le_trans (by exact_mod_cast n1) (b.trans (aux_sym_5684 t (by omega))), fun a => ?_⟩
  obtain ⟨b, aux_sym_8407, aux_sym_6691⟩ := q (P⁻¹.1 *ᵥ a)
  refine ⟨P.1 *ᵥ b, by simpa only [aux_eq_lem_7753] using (aux_sym_5336 b).1 aux_sym_8407, fun u k => ?_⟩
  have := or _ aux_sym_6691 u k
  rwa [show aux_sym_3459 (N • P⁻¹.1 *ᵥ a - b) = (N : ℝ) • aux_sym_3459 (P⁻¹.1 *ᵥ a) - aux_sym_3459 b from funext fun i => by simp, mulVec_sub, mulVec_smul,
    aux_eq_lem_7753, e, ← aux_eq_lem_7753] at this

theorem aux_decl_255 (z : auxDef_961) (n j : ℕ) : ∃ c : ℕ, ∀ (D : AuxStruct54) x P (T : ℝ) (ι : Type) (A : ι → aux_sym_3583 D.n ℝ →ₗ[ℝ] aux_sym_3583 D.n ℝ), D.n ≤ n → aux_sym_7659 D x P T →
    (∀ a i, A a (aux_sym_490 P i) ∈ aux_sym_1056 D.n ∧ 𝐐[D, x] (A a (aux_sym_490 P i)) (A a (aux_sym_490 P i)) ≤ T ^ (j + 1)) → ∃ v, aux_sym_10459 D x (T ^ c) A v :=
  let ⟨c, h⟩ := aux_lem_31893 z n
  ⟨(j + 1) * c, fun D x P T ι A l s k => pow_mul T _ c ▸ h D x P _ ι A l
    (s.mono (le_self_pow₀ (by linarith [s.2.1]) j.succ_ne_zero)) k⟩

theorem aux_sym_6591 {B B' : ℝ} {w x' : aux_sym_3583 D.n ℝ} {c v : Fin D.n → aux_sym_3583 D.n ℝ} (m : x' ∈ D.X) (aux_sym_5336 : aux_sym_10459 D x B (fun _ : Unit => N.A.ad w) c)
    (aux_sym_5555 : aux_sym_10459 D x B' (fun j => N.A.ad (c j)) v) (e : ⁅w, x'⁆ = 0) (h : ∀ u : aux_sym_3583 D.n ℝ, ⁅w, u⁆ = 0 → ⁅x', u⁆ = 0) :
    D.sd x' = 0 ∧ ∃ N : ℕ, N ≤ B' ∧ D.AuxStruct232 x' N := by
  have C := aux_sym_1771 m
  obtain ⟨S, hS⟩ : ∃ S : Submodule ℝ (aux_sym_3583 D.n ℝ), ∀ u, u ∈ S ↔ ∀ j, N.A.ad (c j) u = 0 :=
    ⟨⨅ j, LinearMap.ker (N.A.ad (c j)), fun u => by simp only [Submodule.mem_iInf, LinearMap.mem_ker]⟩
  have sk : ∀ {a b : aux_sym_3583 D.n ℝ}, ⁅a, b⁆ = 0 → ⁅b, a⁆ = 0 := fun q => by rw [← lie_skew, q, neg_zero]
  have a1 : ∀ u ∈ S, ∀ u' : aux_sym_3583 D.n ℝ, ⁅w, u'⁆ = 0 → ⁅u, u'⁆ = 0 := fun u a u' b =>
    (Submodule.span_le (p := LinearMap.ker (N.A.ad u))).2 (Set.range_subset_iff.2 fun j => sk ((hS u).1 a j)) (aux_sym_5336.2.1 u' fun _ => b)
  have a2 : ∀ a ∈ N.aux_sym_10325.aux_sym_6682 S, ∀ b ∈ N.aux_sym_10325.aux_sym_6682 S, ad D.L ℚ a *ᵥ b = 0 := fun a p b q => funext fun i => Rat.cast_eq_zero.1
    (congrFun ((aux_eq_lem_7051 a b).symm.trans (a1 _ p _ (sk (a1 _ q w (lie_self w))))) i)
  have a3 : D.aux_sym_7570 (N.aux_sym_10325.aux_sym_6682 S) x' := ⟨m, fun a p b q => a2 a p b q ▸ zero_mem _, Submodule.span_le.2 (Set.range_subset_iff.2 fun j => by
    obtain ⟨⟨a, r⟩, -, q⟩ := aux_sym_5555.1 j
    rw [← r] at q ⊢
    exact aux_sym_7515 ((hS _).2 q)) (aux_sym_5555.2.1 x' fun j => sk (h _ ((aux_sym_5336.1 j).2.2 ())))⟩
  obtain ⟨N, n0, n1, q⟩ := aux_sym_5555.2.2 fun u a b => C.aux_eq_zero_lem_1274 (by
    rw [AuxStruct67.aux_sym_1750, (aux_lem_18148 D).aux_sym_5344, sk (a1 u ((hS u).2 a) _ e), lie_zero, smul_zero, add_zero, b, neg_zero])
  refine ⟨?_, N, n1, _, a3, fun a p b q => a2 a p b q ▸ zero_mem _, n0, fun a => (q a).imp fun b r => ⟨(hS _).2 r.1, fun u p => ?_⟩⟩
  · rw [AuxStruct54.sd, AuxStruct54.aux_sym_5355, Submodule.finrank_eq_zero.2 (le_bot_iff.1 fun u a => ?_)]
    have := aux_eq_lem_12914 m a.2
    rw [show ad D.L ℝ x' *ᵥ u = 0 from sk (a1 u (aux_lem_31391.2 (fun _ p => (sInf_le a3.2 : D.aux_decl_364 x' ≤ _) p) a.1) _ e), mulVec_zero] at this
    exact neg_eq_zero.1 this.symm
  · have := r.2 _ ((hS _).1 p)
    rw [show (N : ℝ) • aux_sym_3459 a - aux_sym_3459 b = aux_sym_8218 ((N : ℚ) • aux_sym_7755 a - aux_sym_7755 b) from funext fun i => by simp [aux_sym_8218, aux_sym_7755]] at this
    exact Rat.cast_eq_zero.1 ((aux_sym_122.aux_eq_lem_5730 _ _).symm.trans this)

theorem aux_sym_5198 (w : auxDef_4082) (z : auxDef_961) (Z : auxDef_4396) : auxDef_11465 := fun n => by
  obtain ⟨c, w⟩ := aux_lt_lem_1142 w n
  obtain ⟨ζ, -, Z⟩ := Z n
  obtain ⟨c1, aux_sym_7014⟩ := aux_decl_255 z n 4
  obtain ⟨c2, aux_sym_619⟩ := aux_decl_255 z n (2 + (ζ + (n + n + c1)) + (2 + (ζ + (n + n + c1))) + n + 1 + 1)
  obtain ⟨aux_sym_10146, aux_sym_2634⟩ := aux_decl_255 z n c2
  refine ⟨c * (n + 4 + aux_sym_10146), fun D X l s d B α x aux_sym_9577 h k => ?_⟩
  obtain ⟨c0, w⟩ := w D X l s d
  obtain ⟨P, S⟩ := w B x k
  have x0 : (0 : ℝ) ≤ X := X.cast_nonneg
  have aux_sym_8407 : (1 : ℝ) ≤ B := Nat.one_le_cast.2 aux_sym_9577
  have tb : (B : ℝ) ≤ ((X + B + 2) ^ c) ^ 1 := by
    linarith [pow_one ((X + B + 2 : ℝ) ^ c), le_self_pow₀ (show (1 : ℝ) ≤ X + B + 2 by linarith) c0.ne']
  have fin : ((X + B + 2 : ℝ) ^ c) ^ (n + 4 + aux_sym_10146) = ((X + B + 2) ^ (c * (n + 4 + aux_sym_10146)) : ℕ) := by rw [← pow_mul]; norm_cast
  generalize (X + B + 2 : ℝ) ^ c = T at S tb fin
  have t := S.2.1
  have C := aux_sym_1771 S.1
  choose q q0 aux_sym_1323 aux_sym_9054 using fun i => (h i).2.1
  have r := fun i => aux_lem_29334 (h i).1
  have e : ∀ i, aux_sym_1372 (α i) *ᵥ x = x := fun i => (h i).2.2
  have fx : ∀ i u, ((q i : ℝ) • ((aux_sym_1372 (α i)).mulVecLin - LinearMap.id) : aux_sym_3583 D.n ℝ →ₗ[ℝ] aux_sym_3583 D.n ℝ) u = 0 ↔ aux_sym_1372 (α i) *ᵥ u = u := fun i u => by
    show (q i : ℝ) • (aux_sym_1372 (α i) *ᵥ u - u) = 0 ↔ _
    rw [smul_eq_zero_iff_right (Nat.cast_ne_zero.2 (q0 i).ne'), sub_eq_zero]
  obtain ⟨v, v1, v2, -⟩ := aux_sym_7014 D x P T _ (fun i => (q i : ℝ) • ((aux_sym_1372 (α i)).mulVecLin - LinearMap.id)) l S fun i j => by
    show (q i : ℝ) • (aux_sym_1372 (α i) *ᵥ aux_sym_490 P j - aux_sym_490 P j) ∈ _ ∧ 𝐐[D, x] ((q i : ℝ) • (aux_sym_1372 (α i) *ᵥ aux_sym_490 P j - aux_sym_490 P j)) ((q i : ℝ) • _) ≤ _
    have := aux_eq_lem_3448 (r i).1 x (aux_sym_490 P j) (aux_sym_490 P j)
    have a := aux_lem_18243 t (S.aux_sym_62 j) (S.aux_sym_62 j)
    rw [e] at this
    exact ⟨smul_sub (q i : ℝ) _ (aux_sym_490 P j) ▸ sub_mem (aux_mem_lem_1768 (aux_sym_9054 i) (aux_mem_lem_1109 j)) (aux_mem_lem_1897 ⟨q i, rfl⟩ (aux_mem_lem_1109 j)), (aux_eq_lem_14344 _ _).trans_le
      ((aux_lem_2302 t (aux_le_lem_10494 t (q i).cast_nonneg ((Nat.cast_le.2 (aux_sym_1323 i)).trans tb)) ((C.aux_lem_975 _ _).trans
        (by linarith [aux_lem_18243 t a a] : _ ≤ T ^ (1 + 1 + 1))) (C.aux_sym_4426 _)).trans (aux_sym_5684 t (by omega)))⟩
  simp only [fx] at v1 v2
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = 2 + (ζ + (n + n + c1)) := ⟨_, rfl⟩
  rw [← hρ] at aux_sym_619
  obtain ⟨μ, a1⟩ := aux_decl_503 S.1 (fun j => (v1 j).2.1) (Submodule.smul_mem _ (T ^ ρ) (v2 x e))
  have aux_sym_3055 : ∑ j, (μ j : ℝ) • v j ∈ aux_sym_1056 D.n := sum_mem fun j _ => aux_mem_lem_1897 ⟨_, rfl⟩ (v1 j).1
  have aux_sym_2416 : ∀ i, aux_sym_1372 (α i) *ᵥ ∑ j, (μ j : ℝ) • v j = ∑ j, (μ j : ℝ) • v j := fun i => by
    simp only [mulVec_sum, mulVec_smul, fun j => (v1 j).2.2 i]
  generalize ∑ j, (μ j : ℝ) • v j = u at a1 aux_sym_3055 aux_sym_2416
  have p : 0 < T ^ ρ := pow_pos (by linarith) _
  have aux_sym_4166 := (aux_le_lem_5906 (aux_sym_10142 S.1)).trans (aux_le_lem_5953 l t)
  rw [Fintype.card_fin] at a1
  replace a1 := a1.trans (aux_lem_2302 t (aux_le_lem_10494 t (Nat.cast_nonneg _) (aux_le_lem_5953 l t)) le_rfl (by positivity))
  have a2 : ζ * aux_decl_452 D x ((T ^ ρ)⁻¹ • u) ≤ (1 / B) ^ 2 := by
    rw [aux_decl_452, aux_eq_lem_9594, show (T ^ ρ)⁻¹ • u - x = (T ^ ρ)⁻¹ • (u - T ^ ρ • x) by rw [smul_sub, inv_smul_smul₀ p.ne'], aux_eq_lem_14344, one_div,
      inv_pow, inv_pow, mul_left_comm, inv_mul_le_iff₀ (pow_pos p 2), le_mul_inv_iff₀ (by positivity), mul_comm, ← pow_mul]
    exact (aux_lem_2302 t (aux_le_lem_10494 t B.cast_nonneg tb) (aux_lem_2302 t (aux_le_lem_5953 le_rfl t) a1 (C.aux_sym_4426 _)) (mul_nonneg ζ.cast_nonneg (C.aux_sym_4426 _))).trans
      (aux_sym_5684 t (by omega))
  have a3 : (1 / B : ℝ) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one (by linarith)).2 aux_sym_8407)
  obtain ⟨x', m, d1, d2, d3⟩ := Z D l x S.1 _ (a2.trans a3)
  simp only [aux_sym_8511, smul_mulVec, smul_eq_zero_iff_right (inv_ne_zero p.ne')] at d2 d3
  replace d1 := d1.trans a2
  have e0 : ⁅u, x'⁆ = 0 := (d2 x' m).2 rfl
  have aux_sym_6438 : 𝐐[D, x] u u ≤ T ^ (ρ + ρ + n + 1 + 1) := by
    have := C.aux_lem_21772 (u - T ^ ρ • x) (T ^ ρ • x)
    have a := aux_lem_18243 t (a1.trans (aux_sym_5684 t (by omega))) (aux_lem_2302 t (aux_le_lem_10494 t p.le le_rfl) aux_sym_4166 (C.aux_sym_4426 _))
    rw [sub_add_cancel, aux_eq_lem_14344] at this
    linarith [aux_lem_18243 t a a]
  have aux_sym_1028 : ∀ u ∈ aux_sym_1056 D.n, ∀ j, 𝐐[D, x] u u ≤ T ^ j → ∀ i, N.A.ad u (aux_sym_490 P i) ∈ aux_sym_1056 D.n ∧
      𝐐[D, x] (N.A.ad u (aux_sym_490 P i)) (N.A.ad u (aux_sym_490 P i)) ≤ T ^ (j + 1) := fun u a j b i =>
    ⟨aux_mem_lem_810 a (aux_mem_lem_1109 i), (C.aux_decl_381 _ _).trans (aux_lem_2302 t b (S.aux_sym_62 i) (C.aux_sym_4426 _))⟩
  obtain ⟨γ, g1⟩ := aux_sym_619 D x P T Unit (fun _ => N.A.ad u) l S fun _ => aux_sym_1028 u aux_sym_3055 _ aux_sym_6438
  obtain ⟨γ', g2⟩ := aux_sym_2634 D x P T _ (fun j => N.A.ad (γ j)) l S fun j => aux_sym_1028 _ (g1.1 j).1 _ (g1.1 j).2.1
  obtain ⟨s0, M, s1, s2⟩ := aux_sym_6591 m g1 g2 e0 d3
  refine ⟨x', ⟨aux_sym_7659.aux_sym_8070 (P := P) ⟨m, t.trans (le_self_pow₀ (by linarith) (by omega)), fun i => (aux_sym_158 C x' _).trans
    ((aux_lem_2302 t (i := n + 3) ?_ (S.aux_sym_62 i) (C.aux_sym_4426 _)).trans (aux_sym_5684 t (by omega)))⟩ fin.le, s0, M,
      Nat.cast_le.1 (s1.trans ((aux_sym_5684 t (by omega)).trans fin.le)), s2⟩, ⟨m, d1⟩, fun i => (d2 _ ((r i).2 _ m)).1 ?_⟩
  · have := C.aux_lem_21772 (x' - x) x
    rw [sub_add_cancel, ← aux_eq_lem_9594 x (x' - x)] at this
    rw [aux_decl_452] at d1
    rw [pow_add]
    nlinarith [aux_le_lem_5906 (aux_sym_10142 S.1), aux_sym_10707 l t, pow_le_pow_left₀ zero_le_two t 3, D.n.cast_nonneg (α := ℝ)]
  · have := aux_eq_lem_10829 (r i).1 u x'
    rw [e0, aux_sym_2416, mulVec_zero] at this
    exact this.symm

theorem aux_lem_10941 : auxDef_12449 := fun _ => aux_sym_5198

end aux_sym_6671.aux_sym_10278.U

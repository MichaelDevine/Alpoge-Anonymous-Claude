import Proofs.Matrix.MatrixRingHomCoprime
import Proofs.Matrix.MatrixIdealRingHom9

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6390.aux_sym_7508
open Matrix aux_sym_4504 aux_sym_4504.K aux_sym_4504.A aux_sym_4504.aux_sym_6424 AuxStruct54
open aux_sym_5566.aux_sym_10 (aux_sym_2003 aux_sym_78)
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_decl_38 Over auxDef_12172 aux_sym_3395)
variable {p : ℕ} (v : AuxNs6498.aux_sym_360 p)
theorem aux_lem_21902 {z : ℤ} (c : IsCoprime z p) : ∃ w ∈ v.V, w * z = 1 := by
  obtain ⟨r, s, t⟩ := c.map (Int.castRingHom v.V)
  obtain ⟨w, q⟩ := (isUnit_of_mul_isUnit_right ((IsLocalRing.isUnit_or_isUnit_of_add_one t).resolve_right fun q =>
    v.lt.ne (by simpa using (v.V.valuation_eq_one_iff _).1 (isUnit_of_mul_isUnit_right q)))).exists_left_inv
  exact ⟨w, w.2, by simpa using congrArg v.V.subtype q⟩
theorem aux_sym_344 {w : ℂ} (h : w ∈ v.V) : w * p ≠ 1 := fun q => by
  have := congrArg v.V.valuation q
  rw [map_mul, map_one] at this
  exact ((mul_le_of_le_one_left' ((v.V.valuation_le_one_iff w).2 h)).trans_lt v.lt).ne this
theorem aux_lem_28161 {x : ℚ} (h : (x : ℂ) ∈ v.V) : ¬ p ∣ x.den := fun ⟨r, e⟩ => by
  obtain ⟨w, m, q⟩ := aux_lem_21902 v (z := x.num) (Int.isCoprime_iff_gcd_eq_one.2 (Nat.Coprime.coprime_dvd_right ⟨r, e⟩ x.reduced))
  have : (x.num : ℂ) = x * (p * r) := by
    have := x.mul_den_eq_num
    rw [e] at this
    exact_mod_cast this.symm
  exact aux_sym_344 v (mul_mem (mul_mem m h) (natCast_mem _ r)) (by rw [← q, this]; ring)
theorem aux_sym_1945 {F : Type} [Field F] (f : F →+* ℂ) (d : ℕ) (c : d.Coprime p) : IsUnit (d : (v.V.comap f).toSubring) := by
  obtain ⟨w, m, q⟩ := aux_lem_21902 v (Nat.isCoprime_iff_coprime.2 c)
  rw [Int.cast_natCast, ← map_natCast f] at q
  exact IsUnit.of_mul_eq_one ⟨(d : F)⁻¹, show f _ ∈ v.V by rwa [map_inv₀, inv_eq_of_mul_eq_one_left q]⟩
    (Subtype.ext (by simpa using mul_inv_cancel₀ (a := (d : F)) fun z => by simp [z] at q))
variable {D : AuxStruct54} {𝒞 : D.AuxNs171} {α α' β : aux_sym_5046 D.n ℚ} {d j N : ℕ}
theorem complex_lem_184 (h : aux_sym_10430 D D d α) : AuxStruct101 v.V ((d : ℂ) • aux_decl_38 α) := fun a b => by
  obtain ⟨Z, z⟩ := (aux_iff_lem_2089.1 h).2.2.2.2.1
  have z' : (Z a b : ℂ) = d * α a b := by exact_mod_cast (congrFun₂ z a b : (Z a b : ℚ) = d * α a b)
  exact (z' ▸ intCast_mem v.V (Z a b) : (d : ℂ) * α a b ∈ v.V)
theorem aux_lem_27311 : AuxStruct26 D p α → AuxStruct101 v.V (aux_decl_38 α) := fun ⟨d, c, h⟩ => by
  obtain ⟨w, m, q⟩ := aux_lem_21902 v (Nat.isCoprime_iff_coprime.2 c)
  have := (complex_lem_184 v h).smul m
  rwa [smul_smul, ← Int.cast_natCast, q, one_smul] at this
theorem aux_lem_4445 : AuxStruct26 D p α → AuxStruct26 D p α⁻¹ := fun ⟨d, c, h⟩ => ⟨d, c, aux_lem_33225 h⟩
theorem aux_lem_27235 : AuxStruct26 D p α → AuxStruct26 D p β → AuxStruct26 D p (α * β) := fun ⟨_, c, h⟩ ⟨_, c', h'⟩ => ⟨_, c.mul_left c', aux_lem_5129 h h'⟩
theorem aux_lem_26507 {γ} (h : γ ∈ D.aux_sym_5807 N) : AuxStruct26 D p (aux_sym_5088 γ) := ⟨1, Nat.coprime_one_left p, aux_lem_11085 h⟩
variable [Fact p.Prime]
theorem aux_decl_421 (j : ℕ) : (p : ℂ) ^ j ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 aux_decl_168.ne_zero)
theorem aux_lem_12350 (h : aux_sym_10430 D D d α) (k : aux_sym_4055 p α ∈ aux_sym_8795 D p 3) (u : AuxStruct101 v.V (((p ^ j : ℕ) : ℂ) • aux_decl_38 α)) (u' : AuxStruct101 v.V (((p ^ j : ℕ) : ℂ) • aux_decl_38 α⁻¹)) :
    aux_sym_10430 D D (p ^ j) α := by
  have t : ∀ α : aux_sym_5046 D.n ℚ, (∀ q, aux_sym_2031 q 1 (aux_sym_4055 p α)) → AuxStruct101 v.V (((p ^ j : ℕ) : ℂ) • aux_decl_38 α) → ∃ A, aux_sym_3395 A = ((p ^ j : ℕ) : ℚ) • α := fun α i u =>
    aux_sym_10118.1 fun a b => Nat.eq_one_iff_not_exists_prime_dvd.2 fun l pl ld => by
      by_cases z : l = p
      · exact aux_lem_28161 v (by simpa using u a b) (z ▸ ld)
      · refine of_norm_lem_18 (q := ⟨⟨l, pl⟩, z⟩) ?_ ld
        rw [Rat.cast_mul, Rat.cast_natCast, norm_mul]
        exact mul_le_one₀ (aux_sym_10707 _ _) (norm_nonneg _) (i _ a b)
  obtain ⟨-, a, b, c, -⟩ := aux_iff_lem_2089.1 h
  exact aux_iff_lem_2089.2 ⟨pow_pos aux_decl_168.pos _, a, b, c, t _ (fun _ => aux_lem_12701 k) u, t _ (fun q => aux_eq_lem_13502 (p := p) h ▸ aux_iff_lem_890.1 k.2.2 q) u'⟩

variable (e : aux_sym_6649 D 𝒞 p)
abbrev aux_sym_5892 : e.W →+* ℂ := e.w.V.subtype.comp e.ι
def aux_sym_849 : Subfield ℂ := e.K ⊓ RingHom.eqLocusField e.v.σ.toRingHom (RingHom.id ℂ)
variable {e} {g g' : aux_sym_5046 e.s.N ℂ} {F : Matrix (Fin e.s.N) (Fin D.n) e.W} {S : Matrix (Fin D.n) (Fin e.s.N) e.W}
theorem aux_lem_31859 (h : aux_sym_10430 D D d α) (o : auxDef_12172 e.w D α) : auxDef_12172 e.w D α⁻¹ := fun x c => by
  have := o _ (eq_zero_of_complex_lem_74 (aux_lem_33225 h) c)
  rwa [mulVec_mulVec, aux_eq_lem_4216 h, one_mulVec, Iff.comm] at this
theorem of_matrix_lem_220 {a b : Type} (x : Matrix a b e.W) : AuxStruct101 e.w.V (aux_sym_4323 e x) := fun _ _ => (e.ι _).2
theorem aux_lem_22595 {a b : Type} {x y : Matrix a b e.W} (h : aux_sym_4323 e x = aux_sym_4323 e y) : x = y :=
  Matrix.ext fun i j => aux_injective_lem_273 _ (Subtype.ext (congrFun₂ h i j))
theorem aux_eq_lem_4373 : aux_sym_4323 e (1 : aux_sym_4702 e) = 1 := map_one (aux_sym_5892 e).mapMatrix
theorem aux_eq_lem_13512 (x : aux_sym_4702 e) (j : ℕ) : aux_sym_4323 e (x ^ j) = aux_sym_4323 e x ^ j := map_pow (aux_sym_5892 e).mapMatrix x j
theorem aux_eq_lem_7958 (x : Fin e.s.N → e.W) : aux_sym_4323 e (diagonal x) = diagonal fun i => aux_sym_5892 e (x i) := diagonal_map (map_zero (aux_sym_5892 e))
theorem complex_eq_of_matrix_lem_68 {a b : Type} (x : Matrix a b e.W) (j : ℕ) : aux_sym_4323 e ((p : e.W) ^ j • x) = (p : ℂ) ^ j • aux_sym_4323 e x := Matrix.ext fun _ _ =>
  (map_mul (aux_sym_5892 e) _ _).trans (by rw [map_pow, map_natCast]; rfl)
theorem of_matrix_complex_lem_11 {b : Type} {E : Matrix _ b ℂ} {k : aux_sym_4702 e} (u : IsUnit k) : aux_sym_3505 e.w.V E (aux_sym_4323 e k * E) := of_ring_hom_lem_118 (f := aux_sym_5892 e) (fun _ => (e.ι _).2) u
theorem toW (h : ∀ i j, g i j ∈ aux_sym_849 e) (u : AuxStruct101 e.w.V g) : ∃ G : aux_sym_4702 e, aux_sym_4323 e G = g ∧ G.map e.ringHomDef_149 = G :=
  ⟨of fun i j => ⟨⟨g i j, (h i j).1⟩, u i j⟩, rfl, Matrix.ext fun i j => Subtype.ext (Subtype.ext ((e.hK.1 _).trans (h i j).2))⟩
theorem aux_lem_30840 {Γ Γ' : aux_sym_4702 e} (h : L.aux_sym_10576 e.H.L g) (i : g * g' = 1) (s : g ∈ aux_sym_5566.AuxStruct242 e.H ℂ (aux_sym_5566.aux_sym_1389 ⊤ e.μ)) (a : aux_sym_4323 e Γ = (p : ℂ) ^ N • g)
    (b : aux_sym_4323 e Γ' = (p : ℂ) ^ N • g') : aux_sym_10408 p e.H (aux_sym_5566.aux_sym_1389 ⊤ e.μ) N Γ := by
  refine ⟨fun x => aux_lem_22595 ?_, ⟨Γ', aux_lem_22595 ?_⟩, fun i j z => by_contra fun c => z (aux_injective_lem_273 _ (Subtype.ext ?_))⟩
  · have k : ∀ x, aux_sym_4323 e (ad e.H.L _ x) = _ := fun x => (aux_eq_lem_10227 (aux_sym_5892 e) x).symm
    rw [complex_eq_of_matrix_lem_68, aux_sym_561, aux_sym_561, k, k, ← aux_eq_lem_1058, show Γ.map (aux_sym_5892 e) = _ from a, a, smul_mulVec, L.aux_sym_8511, smul_mul_assoc, h,
      smul_mul_assoc, mul_smul_comm]
  · rw [aux_sym_561, a, b, complex_eq_of_matrix_lem_68, aux_eq_lem_4373, smul_mul_smul_comm, i, ← pow_add, two_mul]
  · exact (congrFun₂ a i j).trans (by rw [Matrix.smul_apply, s i j c, smul_zero, map_zero]; rfl)
theorem aux_sym_4613 {u u'} {a b : Fin e.s.N → ℕ} (h : AuxStruct101 e.w.V ((p : ℂ) • g))
    (k : g * aux_sym_4323 e (aux_sym_2003 e.H u * diagonal fun i => (p : e.W) ^ a i) = aux_sym_4323 e (aux_sym_2003 e.H u' * diagonal fun i => (p : e.W) ^ b i)) (i) :
    a i ≤ b i + 1 := not_lt.1 fun l => by
  obtain ⟨r, q⟩ := Nat.exists_eq_add_of_lt l
  have := congrFun₂ k i i
  simp only [aux_sym_2003, diagonal_mul_diagonal, aux_eq_lem_7958, mul_diagonal, diagonal_apply_eq, map_mul, map_pow, map_natCast, q] at this
  have z := congrArg (aux_sym_5892 e) (aux_sym_78 u' (e.H.wt i)).mul_inv
  rw [map_mul, map_one] at z
  refine aux_sym_344 e.w (mul_mem (mul_mem (h i i) (e.ι (aux_sym_78 u (e.H.wt i) * (aux_sym_78 u' (e.H.wt i))⁻¹.1)).2) (pow_mem (natCast_mem _ p) r))
    (mul_left_cancel₀ (aux_decl_421 (p := p) (b i)) ?_)
  change _ * (p * g i i * aux_sym_5892 e _ * _ * _) = _
  rw [map_mul]
  linear_combination aux_sym_5892 e (aux_sym_78 u' (e.H.wt i))⁻¹.1 * this + p ^ b i * z
theorem complex_lem_214 (w : AuxNs4262 p e.W) (aux_sym_3336 : 0 < j) (i : g' * g = 1) {ν} (b : ∀ i, |e.H.wt i ⬝ᵥ ν| ≤ 1) (u)
    (h : AuxStruct101 e.w.V (g * aux_sym_4323 e (aux_sym_2003 e.H u * aux_sym_2935 p e.H ν e.W) ^ j * g')) : AuxStruct101 e.w.V (g * aux_sym_1158 ℂ e.H ν 1 * g') := by
  rw [← aux_eq_lem_13512, aux_sym_2003, aux_sym_2935, diagonal_mul_diagonal, diagonal_pow, aux_eq_lem_7958] at h
  refine proj (u := h) i (fun _ => (e.ι _).2) _ fun i k a a' => ?_
  have := abs_le.1 (b k)
  obtain ⟨c, q⟩ := (aux_lem_11361 w.2 ((aux_sym_78 u (e.H.wt i)).isUnit.pow j).neg (b := (aux_sym_78 u (e.H.wt k) * p ^ (1 - e.H.wt k ⬝ᵥ ν).toNat) ^ j -
    aux_sym_78 u (e.H.wt i) ^ j) (by
      rw [sub_neg_eq_add, sub_add_cancel]
      exact dvd_pow ((dvd_pow_self _ (by omega)).mul_left _) aux_sym_3336.ne')).exists_left_inv
  exact ⟨aux_sym_5892 e c, (e.ι c).2, by
    change _ * (aux_sym_5892 e _ - aux_sym_5892 e _) = 1
    rw [← map_sub, ← map_mul, ← map_one (aux_sym_5892 e), ← q]; simp [a]⟩

variable (F S) in
def aux_decl_43 (α : aux_sym_5046 D.n ℚ) : aux_sym_5046 e.s.N ℂ := aux_sym_4323 e F * aux_decl_38 α * aux_sym_4323 e S
theorem complex_lem_49 (h : aux_sym_10430 D D d α) : AuxStruct101 e.w.V ((d : ℂ) • aux_decl_43 F S α) := by
  rw [aux_decl_43, ← Matrix.smul_mul, ← Matrix.mul_smul]; exact ((of_matrix_lem_220 F).mul (complex_lem_184 _ h)).mul (of_matrix_lem_220 S)
variable (hS : F * S = 1 ∧ ∀ d α, aux_sym_10430 D D d α → Commute (aux_decl_38 α) (aux_sym_4323 e (S * F)))
include hS
theorem aux_sym_98 : aux_sym_4323 e F * aux_sym_4323 e S = 1 := by rw [← aux_sym_561, hS.1, aux_eq_lem_4373]
theorem aux_eq_lem_2883 (h : g * aux_sym_4323 e F = g' * aux_sym_4323 e F) : g = g' := by
  simpa only [Matrix.mul_assoc, aux_sym_98 hS, mul_one] using congrArg (· * aux_sym_4323 e S) h
theorem aux_lem_31454 (h : aux_sym_10430 D D d α) : aux_decl_43 F S α * aux_sym_4323 e F = aux_sym_4323 e F * aux_decl_38 α := by
  rw [aux_decl_43, Matrix.mul_assoc, Matrix.mul_assoc, ← aux_sym_561, hS.2 d α h, aux_sym_561, ← Matrix.mul_assoc, ← Matrix.mul_assoc, aux_sym_98 hS, Matrix.one_mul]
theorem aux_eq_lem_10186 (h : aux_sym_10430 D D d α) : aux_decl_43 F S α * aux_decl_43 F S β = aux_decl_43 F S (α * β) := by
  rw [aux_decl_43.eq_1 F S β, ← Matrix.mul_assoc, ← Matrix.mul_assoc, aux_lem_31454 hS h, aux_decl_43, aux_eq_lem_12289, Matrix.mul_assoc _ (aux_decl_38 α)]
theorem aux_eq_lem_7369 (h : aux_sym_10430 D D d α) : aux_decl_43 F S α * aux_decl_43 F S α⁻¹ = 1 := by rw [aux_eq_lem_10186 hS h, aux_eq_lem_8832 h, aux_decl_43, aux_eq_lem_8533, Matrix.mul_one, aux_sym_98 hS]
variable (f : aux_sym_9612 e F)
include f
theorem aux_lem_22204 (h : aux_sym_10430 D D d α) : L.aux_sym_10576 e.H.L (aux_decl_43 F S α) := fun x => aux_eq_lem_2883 hS (by
  have k : ∀ z, aux_decl_38 α * ad D.L ℂ z = ad D.L ℂ (aux_decl_38 α *ᵥ z) * aux_decl_38 α := B.aux_lem_29620 (Rat.castHom ℂ) h.2.1.1
  have r := f.fr.1.2.1
  rw [← e.hH.2.1] at r
  rw [← one_mulVec x, ← aux_sym_98 hS, ← mulVec_mulVec, mulVec_mulVec _ (aux_decl_43 F S α), Matrix.mul_assoc, ← r, ← Matrix.mul_assoc, Matrix.mul_assoc _ (aux_decl_43 F S α),
    aux_lem_31454 hS h, Matrix.mul_assoc, k, ← Matrix.mul_assoc, r, mulVec_mulVec _ (aux_sym_4323 e F), Matrix.mul_assoc])
theorem aux_mem_lem_366 (h : aux_sym_10430 D D d α) (i j) : aux_decl_43 F S α i j ∈ aux_sym_849 e := by
  have a : (aux_sym_4323 e F).map e.v.σ.toRingHom = aux_sym_4323 e F := by
    conv_rhs => rw [← f.fr.2.1]
    exact Matrix.ext fun i j => (e.hK.1 (F i j).1).symm
  have b : (aux_decl_38 α).map e.v.σ.toRingHom = aux_decl_38 α := Matrix.ext fun _ _ => map_ratCast e.v.σ.toRingHom _
  refine ⟨show _ ∈ e.K from ?_, congrFun₂ (aux_eq_lem_2883 (g := (aux_decl_43 F S α).map e.v.σ.toRingHom) (g' := aux_decl_43 F S α) hS ?_) i j⟩
  · simp only [aux_decl_43, Matrix.mul_apply]
    exact sum_mem fun k _ => mul_mem (sum_mem fun l _ => mul_mem (F i l).1.2 (SubfieldClass.ratCast_mem _ (α l k))) (S k j).1.2
  conv_lhs => rw [← a, ← Matrix.map_mul, aux_lem_31454 hS h, Matrix.map_mul, a, b, ← aux_lem_31454 hS h]
theorem aux_decl_102 : ∃ u, (aux_sym_2003 e.H u).map e.ringHomDef_149 = aux_sym_2003 e.H u ∧ (p : ℂ) • (aux_sym_4323 e F * aux_decl_38 e.δ) = aux_sym_4323 e (aux_sym_2003 e.H u * aux_sym_2935 p e.H e.μ e.W) * aux_sym_4323 e F := by
  obtain ⟨-, ν, t, ⟨ht, st⟩, l, v⟩ := f.ty1 1 1 ⟨0, ⟨⟨0, aux_lem_5485⟩, fun a _ => one_mulVec a, ⟨0, 0, by simp⟩, fun x i l n u v => by
    rw [L.aux_eq_zero_lem_1359, zero_mulVec, eq_comm, smul_eq_zero_iff_left n, Int.cast_eq_zero] at u
    rw [aux_eq_lem_8533, one_mulVec] at v
    rw [u, ← smul_left_injective ℂ n ((one_smul ℂ x).trans v), map_one, zpow_zero]⟩, aux_lem_3587 (pow_pos aux_decl_168.pos _), zero_mem _,
    fun x _ => by rw [L.aux_eq_zero_lem_1359, zero_mulVec]⟩
  obtain ⟨τ, t', ⟨ht', -⟩, ⟨-, -, k, -⟩, v'⟩ := f.ty2 1 (-ν) fun i => by rw [dotProduct_neg, abs_neg]; exact l i
  obtain ⟨u, -, rfl⟩ := aux_sym_5566.aux_sym_10.aux_sym_5469.1 ht
  obtain ⟨u', -, rfl⟩ := aux_sym_5566.aux_sym_10.aux_sym_5469.1 ht'
  rw [pow_one] at k
  rw [one_mul, aux_sym_561] at v
  rw [aux_eq_lem_12289, ← Matrix.mul_assoc, ← aux_lem_31454 hS k, Matrix.mul_assoc, ← Matrix.mul_smul, v, ← Matrix.mul_assoc, aux_sym_561 _ F] at v'
  have e1 := aux_eq_lem_2883 hS v'
  have e2 := congrArg (aux_decl_43 F S τ⁻¹ * ·) e1.symm
  simp only [← mul_assoc, mul_eq_one_comm.1 (aux_eq_lem_7369 hS k), one_mul] at e2
  have : aux_sym_2809 p e.H e.μ 1 ν e.W = (p : e.W) ^ 1 • aux_sym_2935 p e.H e.μ e.W := by
    rw [aux_sym_2935, ← diagonal_smul]
    refine congrArg diagonal (funext fun i => (congrArg _ ?_).trans (pow_add _ _ _))
    have a := aux_sym_4613 (complex_lem_49 k) e1 i
    have b := aux_sym_4613 (complex_lem_49 (aux_lem_33225 k)) e2 i
    have := abs_le.1 (l i)
    have := abs_le.1 (aux_sym_8164 e.toAuxStruct242 i)
    simp only [dotProduct_add, dotProduct_neg, Nat.cast_one, one_smul] at a b ⊢
    omega
  rw [this, mul_smul_comm, complex_eq_of_matrix_lem_68, Matrix.smul_mul, two_mul, pow_add, mul_smul, pow_one, pow_one] at v
  exact ⟨u, st, smul_right_injective _ (Nat.cast_ne_zero.2 aux_decl_168.ne_zero) v⟩
theorem aux_lem_19744 {d'} (h : aux_sym_10430 D D d α) (h' : aux_sym_10430 D D d' α') (o : auxDef_12172 e.w D α) (o' : auxDef_12172 e.w D α')
    (r : aux_sym_3505 e.w.V (aux_sym_4323 e F * aux_decl_38 α) (aux_sym_4323 e F * aux_decl_38 α')) : AuxStruct101 e.w.V (aux_decl_38 (α' * α⁻¹)) := by
  obtain ⟨k, -, u, -, -, r⟩ := r.mul (aux_decl_38 α⁻¹)
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← aux_eq_lem_12289, aux_eq_lem_4216 h, Matrix.mul_one] at r
  rw [← mul_one (aux_decl_38 _), ← add_sub_cancel (aux_sym_4323 e (S * F)) 1, mul_add, hS.2 _ _ (aux_lem_5129 h' (aux_lem_33225 h))]
  refine .add ?_ fun a b => (aux_lem_21280 (aux_lem_33225 h) o' (aux_lem_31859 h o) (fun i => (1 - aux_sym_4323 e (S * F)) i b) ((f.fr.1.2.2.1 _).1
    (funext fun i => ?_))).1 (fun i => aux_lem_851.aux_sym_60 (of_matrix_lem_220 _) i b) a
  · rw [aux_sym_561, Matrix.mul_assoc, r]; exact (of_matrix_lem_220 S).mul (u.mul (of_matrix_lem_220 F))
  · change (aux_sym_4323 e F * (1 - aux_sym_4323 e (S * F) : aux_sym_5046 D.n ℂ) : AuxStruct153 e) i b = 0
    rw [Matrix.mul_sub, aux_sym_561, ← Matrix.mul_assoc, aux_sym_98 hS, Matrix.one_mul, Matrix.mul_one, sub_self]; rfl
theorem inj {d'} (h3 : 3 < p) (h : aux_sym_10430 D D d α) (h' : aux_sym_10430 D D d' α') (o : auxDef_12172 e.w D α) (o' : auxDef_12172 e.w D α') (k : aux_sym_4055 p α ∈ aux_sym_8795 D p 3)
    (k' : aux_sym_4055 p α' ∈ aux_sym_8795 D p 3) (r : aux_sym_3505 e.w.V (aux_sym_4323 e F * aux_decl_38 α) (aux_sym_4323 e F * aux_decl_38 α')) : ∃ γ ∈ D.aux_sym_5807 3, α' = aux_sym_5088 γ * α := by
  have q : aux_sym_4055 p (α' * α⁻¹) ∈ aux_sym_8795 D p 3 := by rw [aux_eq_lem_7517, ← aux_eq_lem_13502 h]; exact aux_lem_15787 k' (aux_lem_17792 h3 k)
  obtain ⟨γ, m, z⟩ := aux_lem_24660 (aux_lem_12350 e.w (j := 0) (aux_lem_5129 h' (aux_lem_33225 h)) q (by simpa using aux_lem_19744 hS f h h' o o' r) (by
    rw [inv_eq_right_inv (aux_sym_5566.aux_sym_10.aux_eq_lem_16063 (aux_eq_lem_8832 h') (aux_eq_lem_14076 h))]
    simpa using aux_lem_19744 hS f h' h o' o r.symm)) (by simp) three_pos (aux_sym_10146 h3) q
  exact ⟨γ, m, by rw [← z, mul_assoc, aux_eq_lem_14076 h, mul_one]⟩
theorem aux_decl_367 (w : AuxNs4262 p e.W) (K : ∀ A A' : aux_sym_5046 e.s.N (aux_sym_849 e), L.aux_sym_10576 e.H.L A → A * A' = 1 →
      AuxStruct101 (e.w.V.comap (aux_sym_849 e).subtype) (A * aux_sym_1158 _ e.H e.μ 1 * A') → AuxStruct101 (e.w.V.comap (aux_sym_849 e).subtype) (A * aux_sym_1158 _ e.H (-e.μ) 1 * A') →
      ∃ m m', L.aux_sym_10576 e.H.L m' ∧ m' * m = 1 ∧ m' ∈ aux_sym_5566.AuxStruct242 e.H _ (aux_sym_5566.aux_sym_1389 ⊤ e.μ) ∧ AuxStruct101 (e.w.V.comap (aux_sym_849 e).subtype) (A * m) ∧
        AuxStruct101 (e.w.V.comap (aux_sym_849 e).subtype) (m' * A')) (h : aux_sym_10430 D D d α) (h1 : aux_sym_10430 D D (p ^ N) (α * (e.δ ^ N)⁻¹)) (aux_sym_3336 : 0 < j)
    (h2 : aux_sym_10430 D D (p ^ j) (α * e.δ ^ j * α⁻¹)) : ∃ Γ, aux_sym_10408 p e.H (aux_sym_5566.aux_sym_1389 ⊤ e.μ) N Γ ∧ Γ.map e.ringHomDef_149 = Γ ∧
      aux_sym_3505 e.w.V (aux_sym_4323 e (Γ * aux_sym_2935 p e.H e.μ e.W ^ N) * aux_sym_4323 e F) ((p : ℂ) ^ (2 * N) • (aux_sym_4323 e F * aux_decl_38 α)) := by
  obtain ⟨u, aux_sym_6786, dl⟩ := aux_decl_102 hS f
  have aux_sym_9569 : ∀ j, (p : ℂ) ^ j • (aux_sym_4323 e F * aux_decl_38 (e.δ ^ j)) = aux_sym_4323 e (aux_sym_2003 e.H u * aux_sym_2935 p e.H e.μ e.W) ^ j * aux_sym_4323 e F := fun j => by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', mul_smul, pow_succ e.δ, aux_eq_lem_12289, ← Matrix.mul_assoc, ← Matrix.smul_mul, ih, Matrix.mul_assoc,
        ← Matrix.mul_smul, dl, pow_succ, Matrix.mul_assoc]
  have h_step_42282 := (aux_lem_9974 f.del.1 f.del.2 N).1
  have aux_sym_4166 : aux_sym_4323 e (aux_sym_2003 e.H u⁻¹ * aux_sym_2935 p e.H (-e.μ) e.W) ^ j * aux_sym_4323 e (aux_sym_2003 e.H u * aux_sym_2935 p e.H e.μ e.W) ^ j = (p : ℂ) ^ (j + j) • 1 := by
    rw [← aux_eq_lem_13512, ← aux_eq_lem_13512, ← aux_sym_561, ← aux_eq_lem_4373, ← complex_eq_of_matrix_lem_68, smul_one_eq_diagonal]
    simp only [aux_sym_2003, aux_sym_2935, diagonal_mul_diagonal, diagonal_pow]
    refine congrArg (aux_sym_4323 e ∘ diagonal) (funext fun i => ?_)
    have := abs_le.1 (aux_sym_8164 e.toAuxStruct242 i)
    rw [Pi.pow_apply, Pi.pow_apply, ← mul_pow, mul_mul_mul_comm, ← Units.val_mul, ← aux_sym_5566.aux_sym_10.aux_eq_lem_4575, inv_mul_cancel, ← pow_add, dotProduct_neg,
      show (1 - -(e.H.wt i ⬝ᵥ e.μ)).toNat + (1 - e.H.wt i ⬝ᵥ e.μ).toNat = 2 by omega, ← two_mul, pow_mul]
    simp [aux_sym_78]
  obtain ⟨β, rfl⟩ : ∃ β, α = β * e.δ ^ N := ⟨_, by rw [mul_assoc α, aux_eq_lem_14076 h_step_42282, mul_one]⟩
  rw [mul_assoc, aux_eq_lem_8832 h_step_42282, mul_one] at h1
  have r := aux_eq_lem_7369 hS h1
  have l := mul_eq_one_comm.1 r
  have aux_sym_2778 : aux_decl_43 F S β * aux_sym_4323 e (aux_sym_2003 e.H u * aux_sym_2935 p e.H e.μ e.W) ^ j * aux_decl_43 F S β⁻¹ = (p : ℂ) ^ j • aux_decl_43 F S (β * e.δ ^ N * e.δ ^ j * (β * e.δ ^ N)⁻¹) := by
    rw [aux_decl_43.eq_1 F S β⁻¹, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (aux_sym_4323 e F), ← aux_sym_9569, Matrix.mul_smul, ← Matrix.mul_assoc,
      aux_lem_31454 hS h1, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_inv_rev, mul_assoc β, pow_mul_comm, ← mul_assoc, mul_assoc β, mul_assoc (e.δ ^ j),
      aux_eq_lem_8832 h_step_42282, mul_one, aux_decl_43, aux_eq_lem_12289, aux_eq_lem_12289, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  have y2 : aux_decl_43 F S β * aux_sym_4323 e (aux_sym_2003 e.H u⁻¹ * aux_sym_2935 p e.H (-e.μ) e.W) ^ j * aux_decl_43 F S β⁻¹ = (p : ℂ) ^ j • aux_decl_43 F S (β * e.δ ^ N * e.δ ^ j * (β * e.δ ^ N)⁻¹)⁻¹ :=
    smul_right_injective _ (aux_decl_421 (p := p) j) (by
      dsimp only
      rw [← mul_one (_ * _ * _), ← aux_eq_lem_7369 hS h2, ← mul_smul_comm, ← smul_mul_assoc, ← aux_sym_2778, ← mul_assoc, ← mul_assoc, ← mul_assoc, mul_assoc _ _ (aux_decl_43 F S β),
        l, mul_one, mul_assoc (aux_decl_43 F S β), aux_sym_4166, mul_smul_comm, mul_one, smul_mul_assoc, r, smul_mul_assoc, one_mul, pow_add, mul_smul])
  have aux_sym_7635 := complex_lem_214 w aux_sym_3336 l (aux_sym_8164 e.toAuxStruct242) u (aux_sym_2778 ▸ Nat.cast_pow (α := ℂ) p j ▸ complex_lem_49 h2)
  have aux_sym_4725 := complex_lem_214 w aux_sym_3336 l (fun i => by rw [dotProduct_neg, abs_neg]; exact aux_sym_8164 e.toAuxStruct242 i) u⁻¹ (y2 ▸ Nat.cast_pow (α := ℂ) p j ▸ complex_lem_49 (aux_lem_33225 h2))
  have a1 := Nat.cast_pow (α := ℂ) p N ▸ complex_lem_49 (F := F) (S := S) h1
  have a2 := Nat.cast_pow (α := ℂ) p N ▸ complex_lem_49 (F := F) (S := S) (aux_lem_33225 h1)
  have hm := aux_lem_22204 hS f h1
  rw [aux_eq_lem_12289, ← Matrix.mul_assoc, ← aux_lem_31454 hS h1, Matrix.mul_assoc, two_mul, pow_add, mul_smul, ← Matrix.mul_smul, aux_sym_9569]
  let s := (aux_sym_849 e).subtype.mapMatrix (m := Fin e.s.N)
  obtain ⟨A, a⟩ : ∃ A, s A = aux_decl_43 F S β := ⟨of fun i j => ⟨_, aux_mem_lem_366 hS f h1 i j⟩, rfl⟩
  obtain ⟨A', a'⟩ : ∃ A, s A = aux_decl_43 F S β⁻¹ := ⟨of fun i j => ⟨_, aux_mem_lem_366 hS f (aux_lem_33225 h1) i j⟩, rfl⟩
  have pm : ∀ ν, aux_sym_1158 ℂ e.H ν 1 = s (aux_sym_1158 _ e.H ν 1) := fun ν => ((diagonal_map (map_zero _)).trans (by simp [aux_sym_1158, apply_ite])).symm
  rw [← a] at r l aux_sym_7635 aux_sym_4725 a1 hm ⊢
  rw [← a'] at r l aux_sym_7635 aux_sym_4725 a2
  rw [pm, ← map_mul, ← map_mul] at aux_sym_7635 aux_sym_4725
  obtain ⟨m, m', aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087, aux_sym_7089⟩ := K A A' (aux_lem_23554 (aux_sym_849 e).subtype.injective hm)
    (Matrix.map_injective (aux_sym_849 e).subtype.injective (show s _ = s _ by rw [map_mul, r, map_one])) aux_sym_7635 aux_sym_4725
  replace aux_sym_6691 : s m' * s m = 1 := by rw [← map_mul, aux_sym_6691, map_one]
  replace aux_sym_9087 : AuxStruct101 e.w.V (s A * s m) := map_mul s A m ▸ aux_sym_9087
  replace aux_sym_7089 : AuxStruct101 e.w.V (s m' * s A') := map_mul s m' A' ▸ aux_sym_7089
  have fx : ∀ m i j, ((p : ℂ) ^ N • s m) i j ∈ aux_sym_849 e := fun m i j => mul_mem (pow_mem (natCast_mem _ p) N) (m i j).2
  obtain ⟨Γ, c1, c2⟩ := toW (fx m') (by have := aux_sym_7089.mul a1; rwa [mul_smul_comm, mul_assoc, l, mul_one] at this)
  obtain ⟨Γ', aux_sym_10146, -⟩ := toW (fx m) (by have := a2.mul aux_sym_9087; rwa [smul_mul_assoc, ← mul_assoc, l, one_mul] at this)
  have aux_sym_5862 : aux_sym_2003 e.H u ^ N = aux_sym_2003 e.H (u ^ N) := N.rec (by simp [aux_sym_5566.aux_sym_10.aux_eq_lem_4341]) fun N ih => by rw [pow_succ, pow_succ, ih, aux_sym_5566.aux_sym_10.aux_sym_1641]
  refine ⟨Γ * aux_sym_2003 e.H (u ^ N), aux_lem_30840 (Γ' := aux_sym_2003 e.H (u ^ N)⁻¹ * Γ') ((aux_sym_5566.of_ring_hom_lem_175 _ aux_sym_8407).mul (aux_sym_5566.of_ring_hom_lem_175 (aux_sym_5892 e) (aux_sym_5566.aux_sym_10.aux_lem_24200 (u ^ N))))
    (aux_sym_5566.aux_sym_10.aux_eq_lem_16063 aux_sym_6691 ((aux_sym_561 _ _).symm.trans (by rw [aux_sym_5566.aux_sym_10.aux_eq_lem_13438, aux_eq_lem_4373]))) (aux_sym_5566.aux_mem_lem_1909 (fun i j c => ?_) (fun i j c => ?_) (aux_sym_5566.aux_sym_10.aux_mem_lem_19 _))
    (by rw [aux_sym_561, c1, smul_mul_assoc]; rfl) (by rw [aux_sym_561, aux_sym_10146, mul_smul_comm]), ?_, _, _, aux_sym_9087, aux_sym_7089, ?_, ?_⟩
  · exact (congrArg (aux_sym_849 e).subtype (aux_sym_5404 i j c)).trans (map_zero _)
  · exact (congrArg (aux_sym_5892 e) (aux_sym_5566.aux_mem_lem_911 (zero_mem _) _ i j c)).trans (map_zero _)
  · rw [Matrix.map_mul, c2, ← aux_sym_5862, Matrix.map_pow, aux_sym_6786]
  · exact aux_sym_5566.aux_sym_10.aux_eq_lem_16063 aux_sym_6691 l
  · rw [← aux_sym_5862, mul_assoc Γ, ← Commute.mul_pow (commute_diagonal _ _), aux_sym_561 Γ, c1, aux_eq_lem_13512, smul_mul_assoc, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_assoc (s m'), ← Matrix.mul_assoc (_ * s m), mul_assoc, mul_eq_one_comm.1 aux_sym_6691, mul_one]

end aux_sym_6671.aux_sym_6390.aux_sym_7508

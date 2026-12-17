import Proofs.IntermediateField.IntermediateFieldPolyMatrixMem3
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationDefs15

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.aux_sym_10271
open Matrix Module Complex aux_sym_6671.L aux_sym_6671.Top.U aux_sym_6671.H.AuxNs3977 aux_sym_6671.aux_sym_2902.PolyMatrixNs23 aux_sym_6671.Top.AuxNs6648
open AuxNs5964 (aux_sym_5908 aux_sym_638)
open aux_sym_7836 (AuxNs5604)
open H (aux_sym_255)
open AuxNs6498 (aux_sym_10430)
variable {n : ℕ} {D : AuxStruct54} {x y : aux_sym_3583 D.n ℝ} {α β : aux_sym_5046 D.n ℚ} {d d' : ℕ}

theorem aux_sym_7909 (c : D.aux_sym_3590 y) (K : Top.aux_sym_6424) [FiniteDimensional ℚ K] [IsGalois ℚ K] (aux_sym_2360 : I ∈ K) (aux_sym_10871 : ∀ i, aux_sym_135 y i ∈ K) :
    ∃ s : (K ≃ₐ[ℚ] K) → aux_sym_5908, (∀ τ (a : K), s τ a = τ a) ∧ ∀ a ∈ K, a ≠ 0 → ∃ g, D.AuxNs199 D g ∧ aux_sym_4062 g *ᵥ y = y ∧
      g.map Rat.cast = ((Finset.univ.toList.map s).map fun σ : ℂ ≃+* ℂ => (aux_sym_255 D y a).map σ).prod := by
  classical
  let ι : aux_sym_5046 D.n K →+* aux_sym_5046 D.n ℂ := (algebraMap K ℂ).mapMatrix
  have inj : Function.Injective ι := map_injective (algebraMap K ℂ).injective
  have aux_sym_10448 : ∀ a ∈ K, ∀ M ∈ ι.range, a • M ∈ ι.range := fun a h _ ⟨M, e⟩ => e ▸ ⟨(⟨a, h⟩ : K) • M, rfl⟩
  have aux_sym_6612 : D.aux_sym_905 y ∈ ι.range := ⟨ad D.L K fun i => ⟨_, aux_sym_10871 i⟩, aux_eq_lem_10227 _ _⟩
  have aux_sym_5555 : (2 : ℂ)⁻¹ ∈ K := inv_mem (ofNat_mem K 2)
  have r1 : D.aux_sym_68 y ∈ ι.range := neg_mem (aux_sym_10448 _ aux_sym_5555 _ (add_mem (aux_sym_10448 _ aux_sym_2360 _ aux_sym_6612) (pow_mem aux_sym_6612 2)))
  have r2 : D.pm y ∈ ι.range := aux_sym_10448 _ aux_sym_5555 _ (sub_mem (aux_sym_10448 _ aux_sym_2360 _ aux_sym_6612) (pow_mem aux_sym_6612 2))
  choose s hs using fun τ : K ≃ₐ[ℚ] K => (aux_sym_9078.F.aux_lem_3728 K.toSubfield (Finsupp.Countable.of_moduleFinite (R := ℚ) (M := K))).1
    ((algebraMap K ℂ).comp (τ : K →+* K))
  replace hs : ∀ (τ : K ≃ₐ[ℚ] K) (a : K), s τ a = τ a := hs
  have cm : ∀ (σ : ℂ ≃+* ℂ) a b, Commute ((aux_sym_255 D y a).map σ) (aux_sym_255 D y b) := fun σ a b => by
    have k : Commute (σ.symm.mapMatrix (D.aux_sym_905 y)) (D.aux_sym_905 y) := by
      have := aux_eq_lem_5927 (L := D.L) (aux_sym_135 y) (σ.symm ∘ aux_sym_135 y)
      rw [show ad D.L ℂ (aux_sym_135 y) *ᵥ _ = 0 from eq_zero_of_ring_hom_complex_lem c _, aux_eq_zero_lem_1359] at this
      exact (congrArg (Commute · _) (aux_eq_lem_10227 σ.symm.toRingHom (aux_sym_135 y))).mpr (sub_eq_zero.1 this.symm).symm
    exact of_complex_lem_771 b ((congrArg (Commute _) (σ.mapMatrix.apply_symm_apply _)).mp ((of_complex_lem_771 a k).map σ.mapMatrix).symm)
  refine ⟨s, hs, fun a aux_sym_5702 a0 => ?_⟩
  have l1 := Finset.nodup_toList (Finset.univ : Finset (K ≃ₐ[ℚ] K))
  have aux_sym_1247 := fun τ : K ≃ₐ[ℚ] K => Finset.mem_toList.2 (Finset.mem_univ τ)
  generalize (Finset.univ : Finset (K ≃ₐ[ℚ] K)).toList = l at l1 aux_sym_1247 ⊢
  obtain ⟨m, hm⟩ : aux_sym_255 D y a ∈ ι.range := add_mem (add_mem (aux_sym_10448 _ aux_sym_5702 _ r1) (aux_sym_10448 _ (inv_mem aux_sym_5702) _ r2))
    (sub_mem (sub_mem (one_mem _) r1) r2)
  have e : ∀ τ : K ≃ₐ[ℚ] K, (aux_sym_255 D y a).map (s τ) = ι (m.map τ) := fun τ => hm ▸ Matrix.ext fun i j => hs τ _
  have mp : ∀ ρ τ : K ≃ₐ[ℚ] K, (ρ : K →+* K).mapMatrix (m.map τ) = m.map (ρ * τ) := fun _ _ => rfl
  have c2 : ∀ ρ τ : K ≃ₐ[ℚ] K, Commute (m.map ρ) (m.map τ) := fun ρ τ => by
    have := Commute.map (Commute.of_map inj (x := m.map (τ⁻¹ * ρ)) (y := m) (by
      rw [← e, hm]; exact cm _ a a)) (τ : K →+* K).mapMatrix
    rwa [mp, mul_inv_cancel_left] at this
  choose g hg using fun i j => (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ)
    ((l.map fun τ : K ≃ₐ[ℚ] K => m.map τ).prod i j)).2 fun ρ => congrFun (congrFun ((map_list_prod
      (ρ : K →+* K).mapMatrix _).trans (List.Perm.prod_eq' (by
        rw [List.map_map, show _ ∘ _ = (fun τ : K ≃ₐ[ℚ] K => m.map τ) ∘ (ρ * ·) from funext (mp ρ), ← List.map_map]
        exact ((List.perm_ext_iff_of_nodup l1 (l1.map (mul_right_injective ρ))).2 fun τ => iff_of_true (aux_sym_1247 τ)
          (List.mem_map.2 ⟨ρ⁻¹ * τ, aux_sym_1247 _, mul_inv_cancel_left _ _⟩)).map _)
        (List.pairwise_map.2 (List.pairwise_of_forall c2))).symm) i) j
  have eg : (of g).map (Rat.cast : ℚ → ℂ) = ((l.map s).map fun σ : ℂ ≃+* ℂ => (aux_sym_255 D y a).map σ).prod := by
    rw [List.map_map, show (fun σ : ℂ ≃+* ℂ => (aux_sym_255 D y a).map σ) ∘ s = ι ∘ fun τ : K ≃ₐ[ℚ] K => m.map τ from funext e,
      ← List.map_map, ← map_list_prod]
    exact Matrix.ext fun i j => (map_ratCast (algebraMap K ℂ) _).symm.trans (congrArg (algebraMap K ℂ) (hg i j))
  obtain ⟨g1, g2, aux_sym_8244⟩ : aux_sym_10576 D.L ((of g).map (Rat.cast : ℚ → ℂ)) ∧ IsUnit ((of g).map (Rat.cast : ℚ → ℂ)) ∧
      (of g).map (Rat.cast : ℚ → ℂ) *ᵥ aux_sym_135 y = aux_sym_135 y := by
    rw [eg]
    refine List.prod_induction (fun M => aux_sym_10576 D.L M ∧ IsUnit M ∧ M *ᵥ aux_sym_135 y = aux_sym_135 y) (fun M M' p q => ⟨p.1.mul q.1,
      p.2.1.mul q.2.1, by rw [← mulVec_mulVec, q.2.2, p.2.2]⟩) ⟨fun x => by rw [one_mul, mul_one, one_mulVec], isUnit_one,
        one_mulVec _⟩ fun M k => ?_
    obtain ⟨σ, -, rfl⟩ := List.mem_map.1 k
    obtain ⟨h1, h2⟩ := aux_lem_7313 c.1 a0
    have z : aux_sym_255 D y a *ᵥ (σ.symm ∘ aux_sym_135 y) = σ.symm ∘ aux_sym_135 y := by
      rw [eq_of_complex_lem_237 a (s := 0) (by rw [aux_decl_427, smul_mulVec, show ad D.L ℂ (aux_sym_135 y) *ᵥ _ = 0 from eq_zero_of_ring_hom_complex_lem c _, smul_zero, zero_smul])]
      simp [aux_sym_78]
    refine ⟨aux_lem_29620 σ.symm.toRingHom ((congrArg _ (σ.mapMatrix.symm_apply_apply _)).mpr h1),
      (IsUnit.of_mul_eq_one _ h2).map σ.mapMatrix, funext fun i => ?_⟩
    have := σ.toRingHom.map_mulVec (aux_sym_255 D y a) (σ.symm ∘ aux_sym_135 y) i
    rw [z, show σ.toRingHom ∘ σ.symm ∘ aux_sym_135 y = aux_sym_135 y from funext fun j => σ.apply_symm_apply _] at this
    exact this.symm.trans (σ.apply_symm_apply _)
  have fx : aux_sym_4062 (of g) *ᵥ y = y := funext fun i => ofReal_injective (congrFun ((eq_of_matrix_lem_759 _ y).trans ((congrArg (· *ᵥ aux_sym_135 y)
    (Matrix.ext fun i j => ofReal_ratCast _)).trans aux_sym_8244)) i)
  exact ⟨of g, aux_lem_12688 c.1 g1 g2 fx, fx, eg⟩

theorem aux_sym_10118 {A : aux_sym_5046 n ℚ} : (∀ i j, (d * A i j).den = 1) ↔ ∃ B : aux_sym_5046 n ℤ, B.map (Int.castRingHom ℚ) = (d : ℚ) • A :=
  ⟨fun h => ⟨of fun i j => (d * A i j).num, Matrix.ext fun i j => Rat.coe_int_num_of_den_eq_one (h i j)⟩,
    fun ⟨B, e⟩ i j => (congrArg Rat.den (congrFun₂ e i j)).symm.trans (Rat.den_intCast _)⟩
theorem aux_lem_509 {A B : aux_sym_5046 n ℚ} (h : ∀ i j, (d * A i j).den = 1) (h' : ∀ i j, (d' * B i j).den = 1) :
    ∀ i j, ((d * d' : ℕ) * (A * B) i j).den = 1 :=
  let ⟨a, e⟩ := aux_sym_10118.1 h; let ⟨b, e'⟩ := aux_sym_10118.1 h'
  aux_sym_10118.2 ⟨a * b, by rw [Matrix.map_mul, e, e', smul_mul_smul_comm, Nat.cast_mul]⟩
theorem aux_lem_4254 (h : D.Hom D α) (h' : D.Hom D β) : D.Hom D (α * β) := ⟨aux_sym_10518.mul h'.1 h.1, fun y a => by
  change aux_sym_4062 (α * β) *ᵥ y ∈ _
  rw [aux_eq_lem_15563, ← mulVec_mulVec]
  exact h.2 _ (h'.2 y a)⟩
theorem aux_lem_5129 (h : aux_sym_10430 D D d α) (h' : aux_sym_10430 D D d' β) : aux_sym_10430 D D (d * d') (α * β) :=
  let ⟨a, b, γ, e, f, g, i⟩ := h; let ⟨a', b', γ', e', f', g', i'⟩ := h'
  ⟨mul_pos a a', aux_lem_4254 b b', γ' * γ, aux_lem_4254 e' e, by rw [mul_assoc, ← mul_assoc γ, f, one_mul, f'],
    by rw [mul_assoc, ← mul_assoc β, g', one_mul, g], fun k l => ⟨aux_lem_509 (fun k l => (i k l).1) (fun k l => (i' k l).1) k l,
      mul_comm d' d ▸ aux_lem_509 (fun k l => (i' l k).2) (fun k l => (i l k).2) l k⟩⟩
theorem aux_lem_33225 (h : aux_sym_10430 D D d α) : ∃ β, aux_sym_10430 D D d β ∧ β * α = 1 :=
  let ⟨a, b, γ, e, f, g, i⟩ := h; ⟨γ, ⟨a, e, α, b, g, f, fun k l => (i l k).symm⟩, f⟩
theorem aux_lem_15935 (lv : F.aux_sym_3085) {γ} (h : γ ∈ D.aux_sym_5807 3) : aux_sym_10430 D D 1 (aux_sym_5088 γ) :=
  have k := fun γ (h : γ ∈ D.aux_sym_5807 3) => ((lv D 3).2 γ (((lv D 3).1 γ).1 h).1).2.2
  ⟨one_pos, k γ h, aux_sym_5088 γ⁻¹, k _ (inv_mem h), (aux_eq_lem_10532 γ).2, (aux_eq_lem_10532 γ).1, fun i j => by simp [aux_sym_5088]⟩
theorem complex_eq_lem_184 (h : D.Hom D α) (e : aux_sym_4062 α *ᵥ x = x) (σ : aux_sym_5908) : ad D.L ℂ (aux_sym_260 x σ) * aux_sym_3042 ℂ α = aux_sym_3042 ℂ α * ad D.L ℂ (aux_sym_260 x σ) := by
  rw [aux_sym_10518.aux_decl_221 ℂ h.1, aux_sym_260, ← aux_sym_178, mulVec_smul, show aux_sym_3042 ℂ α *ᵥ aux_sym_135 x = aux_sym_135 x from (congrArg (· *ᵥ aux_sym_135 x)
    (Matrix.ext fun i j => (ofReal_ratCast _).symm)).trans ((eq_of_matrix_lem_759 _ x).symm.trans (congrArg aux_sym_135 e))]
theorem aux_lem_12350 {p : ℕ} (v : AuxNs5604 p) (hx : x ∈ D.X) (h : D.AuxNs199 D α) (e : aux_sym_4062 α *ᵥ x = x) (a : aux_sym_3042 ℂ α ∈ (aux_sym_7508 v.aux_sym_2268).matrix) {M}
    (b : M ∈ (aux_sym_7508 v.aux_sym_2268).matrix) (i : aux_sym_3042 ℂ α * M = 1) : ∃ d, d.Coprime p ∧ aux_sym_10430 D D d α := by
  have u : IsUnit α.det := Ne.isUnit fun z => by
    have := congrArg det i
    rw [det_mul, aux_sym_3042, ← Rat.cast_det, z, Rat.cast_zero, zero_mul, det_one] at this
    exact zero_ne_one this
  have f := nonsing_inv_mul α u
  obtain rfl : aux_sym_3042 ℂ α⁻¹ = M := by rw [← mul_one (aux_sym_3042 ℂ α⁻¹), ← i, ← mul_assoc, ← eq_of_matrix_lem_643, f, aux_eq_lem_9661, one_mul]
  have k : ∀ (t : ℚ) (d : ℕ), t.den ∣ d → (d * t).den = 1 := by
    rintro t _ ⟨s, rfl⟩
    rw [Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num, ← Int.cast_natCast, ← Int.cast_mul, Rat.den_intCast]
  refine ⟨∏ q : _ × _, (α q.1 q.2).den * (α⁻¹ q.2 q.1).den, Nat.Coprime.prod_left fun q _ =>
    (coprime_lem_18 v (a _ _)).mul_left (coprime_lem_18 v (b _ _)), Finset.prod_pos fun q _ => mul_pos (Rat.den_pos _) (Rat.den_pos _), h.2.2, α⁻¹,
    (aux_lem_12688 hx (aux_sym_10576.aux_decl_130 (aux_sym_10518.aux_decl_221 ℂ h.2.2.1) i) (IsUnit.of_mul_eq_one_right _ i) (by
      rw [← congrArg (aux_sym_4062 α⁻¹ *ᵥ ·) e, mulVec_mulVec, ← aux_eq_lem_15563, f, aux_eq_lem_4667, one_mulVec])).2.2, f, mul_nonsing_inv α u, fun i j => ?_⟩
  have := Finset.dvd_prod_of_mem (fun q : _ × _ => (α q.1 q.2).den * (α⁻¹ q.2 q.1).den) (Finset.mem_univ (i, j))
  exact ⟨k _ _ ((dvd_mul_right _ _).trans this), k _ _ ((dvd_mul_left _ _).trans this)⟩
theorem aux_eq_lem_3943 (a : ℂ) (σ : aux_sym_5908) : (aux_sym_255 D x a).map σ = σ a • complexDef_523 (ad D.L ℂ (aux_sym_260 x σ)) + (σ a)⁻¹ • complexDef_267 (ad D.L ℂ (aux_sym_260 x σ)) +
    (1 - complexDef_523 (ad D.L ℂ (aux_sym_260 x σ)) - complexDef_267 (ad D.L ℂ (aux_sym_260 x σ))) := by
  have s : ∀ (c : ℂ) (M : aux_sym_5046 D.n ℂ), σ.toRingHom.mapMatrix (c • M) = σ c • σ.toRingHom.mapMatrix M := fun c M =>
    Matrix.ext fun i j => map_mul σ _ _
  change σ.toRingHom.mapMatrix _ = _
  simp only [complex_eq_lem_159, aux_sym_255, aux_eq_lem_15987, aux_eq_lem_16556, complexDef_523, complexDef_267, map_add, map_sub, map_mul, map_one, s, map_inv₀, map_ofNat]
theorem eq_of_complex_lem_941 (a : ℂ) (σ : aux_sym_5908) {s : ℂ} {z} (e : ad D.L ℂ (aux_sym_260 x σ) *ᵥ z = s • z) : (aux_sym_255 D x a).map σ *ᵥ z = aux_sym_78 (σ a) s • z := by
  simp only [aux_eq_lem_3943, complexDef_523, complexDef_267, add_mulVec, sub_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, e, mulVec_smul, aux_sym_78]
  module
theorem aux_mem_lem_1011 {R : Subring ℂ} {a : ℂ} {σ : aux_sym_5908} (t : (2 : ℂ)⁻¹ ∈ R) (h : ∀ i, aux_sym_260 x σ i ∈ R) (a1 : σ a ∈ R) (a2 : (σ a)⁻¹ ∈ R) :
    (aux_sym_255 D x a).map σ ∈ R.matrix := by
  have s : ∀ c ∈ R, ∀ M : aux_sym_5046 D.n ℂ, M ∈ R.matrix → c • M ∈ R.matrix := fun c u M w i j => R.mul_mem u (w i j)
  have k : ad D.L ℂ (aux_sym_260 x σ) ∈ R.matrix := sum_mem fun i _ => s _ (h i) _ fun _ _ => intCast_mem R _
  have aux_sym_5336 : complexDef_523 _ ∈ R.matrix := s _ t _ (sub_mem (mul_mem k k) k)
  have aux_sym_5555 : complexDef_267 _ ∈ R.matrix := s _ t _ (add_mem k (mul_mem k k))
  exact aux_eq_lem_3943 a σ ▸ add_mem (add_mem (s _ a1 _ aux_sym_5336) (s _ a2 _ aux_sym_5555)) (sub_mem (sub_mem (one_mem _) aux_sym_5336) aux_sym_5555)
theorem prod_eq_of_complex_list_lem_5 {ι : Type} {M : ι → aux_sym_5046 n ℂ} {f : ι → ℂ} {z} (h : ∀ i, M i *ᵥ z = f i • z) (l : List ι) :
    (l.map M).prod *ᵥ z = (l.map f).prod • z := by
  induction l with
  | nil => simp
  | cons i l ih => rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, ← mulVec_mulVec, ih, mulVec_smul, h, smul_smul,
      mul_comm]
def aux_sym_8248 (k : ℤ) : ℤ := if k = 0 then 2 else if k = 1 then 4 else 1
theorem aux_sym_10146 {k : ℤ} (h : |k| ≤ 1) : k = 0 ∨ k = 1 ∨ k = -1 := by have := abs_le.1 h; omega
section
variable {p : ℕ} (v : AuxNs5604 p) {a b : ℂ} {k k' : ℤ}
theorem aux_le_lem_6131 (h : IsIntegral ℤ a) : v.ν a ≤ 1 := aux_mem_lem_276 { aux_sym_7508 v.aux_sym_2268 with
  mem_or_inv_mem' := fun x => (le_total (v.ν x) 1).imp id fun l => (map_inv₀ v.ν x).trans_le (inv_le_one_of_one_le₀ l) } h
theorem aux_eq_lem_4210 (h : v.ν (a - 1) < 1) : v.ν a = 1 := by simpa using aux_lem_337 v.aux_sym_2268 h
theorem aux_lt_lem_794 (h : v.ν (a - 1) < 1) (h' : v.ν (b - 1) < 1) : v.ν (a * b - 1) < 1 := by
  rw [show a * b - 1 = a * (b - 1) + (a - 1) by ring]
  exact aux_lt_lem_84 v.aux_sym_2268 (by rwa [map_mul, aux_eq_lem_4210 v h, one_mul]) h
theorem aux_lem_24713 (h : v.ν (a - 1) < 1) (l : |k| ≤ 1) : v.ν (aux_sym_78 a k - 1) < 1 ∧ aux_sym_78 (2 * a) k * aux_sym_8248 k = 2 * aux_sym_78 a k := by
  have a0 : a ≠ 0 := v.ν.pos_iff.1 (one_pos.trans_eq (aux_eq_lem_4210 v h).symm)
  obtain rfl | rfl | rfl := aux_sym_10146 l
  · simp [aux_sym_78, aux_sym_8248]
  · refine ⟨?_, by simp [aux_sym_78, aux_sym_8248]; ring⟩
    rwa [show aux_sym_78 a (1 : ℤ) - 1 = -a⁻¹ * (a - 1) by simp [aux_sym_78]; field_simp; ring, map_mul, v.ν.map_neg, map_inv₀, aux_eq_lem_4210 v h,
      inv_one, one_mul]
  · exact ⟨by simpa [aux_sym_78] using h, by simp [aux_sym_78, aux_sym_8248]⟩
theorem aux_eq_lem_7455 (aux_sym_8279 : ¬ p ∣ 6) (l : |k| ≤ 1) (l' : |k'| ≤ 1) (h : v.ν (a * aux_sym_8248 k / 2 - 1) < 1) (h' : v.ν (b * aux_sym_8248 k' / 2 - 1) < 1)
    (e : v.ν (a - b) < 1) : k = k' := by_contra fun z => by
  have u : ∀ t : ℤ, t ∣ 6 ^ 2 → v.ν t = 1 := fun t w => aux_sym_303 v.aux_sym_2268 v.hp.1 (AuxNs5964.aux_lem_102 v) fun q =>
    aux_sym_8279 (v.hp.1.dvd_of_dvd_pow (n := 2) (by exact_mod_cast q.trans w))
  have t : aux_sym_8248 k ∣ 6 ^ 2 ∧ aux_sym_8248 k' ∣ 6 ^ 2 ∧ aux_sym_8248 k - aux_sym_8248 k' ∣ 6 ^ 2 := by
    revert z
    obtain rfl | rfl | rfl := aux_sym_10146 l <;> obtain rfl | rfl | rfl := aux_sym_10146 l' <;> decide
  have aux_sym_8753 : v.ν 2 = 1 := by simpa using u 2 (by decide)
  have aux_sym_8407 := aux_eq_lem_4210 v h'
  rw [map_div₀, map_mul, u _ t.2.1, aux_sym_8753, mul_one, div_one] at aux_sym_8407
  have := aux_lt_lem_264 v.aux_sym_2268 (aux_lt_lem_264 v.aux_sym_2268 h h') (show v.ν ((a - b) * aux_sym_8248 k / 2) < 1 by rwa [map_div₀, map_mul, u _ t.1, aux_sym_8753, mul_one, div_one])
  rw [show _ - _ - (a - b) * aux_sym_8248 k / 2 = b * (aux_sym_8248 k - aux_sym_8248 k' : ℤ) / 2 by push_cast; ring, map_div₀, map_mul, u _ t.2.2, aux_sym_8753, aux_sym_8407] at this
  simp at this
end

def aux_sym_7723 (D : AuxStruct54) {p : ℕ} (v : AuxNs5604 p) (x : aux_sym_3583 D.n ℝ) (δ : aux_sym_5046 D.n ℚ) : Prop := (∃ d, d.Coprime p ∧ aux_sym_10430 D D d δ) ∧ AuxNs6498.aux_sym_79 δ x = x ∧
  ∃ wt : ℂ → ℤ, (∀ z b, AuxNs6498.aux_decl_38 δ *ᵥ z = b • z → ad D.L ℂ (I • aux_sym_135 x) *ᵥ z = (wt b : ℂ) • z) ∧
    ∀ b ∈ aux_sym_638 δ, (∀ ε : ℝ, 0 < ε → ∃ q : ℚ, v.ν (b - q) < ε) ∧ ∀ b' ∈ aux_sym_638 δ, v.ν (b - b') < 1 → wt b = wt b'
theorem aux_decl_305 (c : D.aux_sym_3590 x) {N p : ℕ} (aux_sym_9054 : D.AuxNs313 (D.aux_decl_364 x) N) (v : AuxNs5604 p) (aux_sym_8279 : ¬ p ∣ 6) (aux_sym_1137 : ¬ (p : ℤ) ∣ N * (aux_sym_9261 D.L ℤ).det)
    (K : Top.aux_sym_6424) [FiniteDimensional ℚ K] [IsGalois ℚ K] (aux_sym_2360 : I ∈ K) (aux_sym_4128 : ∀ i, aux_sym_135 x i ∈ K) (o : AuxNs5964.One v K) :
    ∃ δ, aux_sym_7723 D v x δ := by
  classical
  obtain ⟨s, hs, t⟩ := aux_sym_7909 c K aux_sym_2360 aux_sym_4128
  obtain ⟨a, a1, a2⟩ := aux_sym_8840 v.aux_sym_2268 v.hp.1.ne_zero (AuxNs5964.aux_lem_102 v) o.2
  have aux_sym_8753 : v.ν 2 = 1 := by
    simpa using aux_sym_303 v.aux_sym_2268 v.hp.1 (AuxNs5964.aux_lem_102 v) (t := 2) fun q => aux_sym_8279 ((Int.natCast_dvd.1 q).trans (by decide))
  replace a1 : v.ν (a / 2 - 1) < 1 := by rwa [show (a : ℂ) / 2 - 1 = (a - 2) / 2 by ring, map_div₀, aux_sym_8753, div_one]
  have a3 : ∀ τ, v.ν (s τ a) = 1 := fun τ => by
    rw [hs]
    obtain rfl | e := eq_or_ne τ 1
    · simpa [aux_sym_8753] using aux_eq_lem_4210 v a1
    · exact aux_eq_lem_4210 v (a2 τ e)
  have a0 : (a : ℂ) ≠ 0 := fun z => by simpa [z] using a3 1
  obtain ⟨g, g1, g2, aux_sym_8244⟩ := t a a.2 a0
  rw [List.map_map] at aux_sym_8244
  have hi : ∀ σ i, aux_sym_260 x σ i ∈ aux_sym_7508 v.aux_sym_2268 := fun σ i => by
    have := aux_le_lem_6131 v (det_lem_9 c aux_sym_9054 σ i)
    rwa [← Int.cast_natCast, ← Int.cast_mul, map_mul, aux_sym_303 v.aux_sym_2268 v.hp.1 (AuxNs5964.aux_lem_102 v) aux_sym_1137, one_mul] at this
  have t2 : (2 : ℂ)⁻¹ ∈ aux_sym_7508 v.aux_sym_2268 := (map_inv₀ v.ν 2).trans_le (by rw [aux_sym_8753, inv_one])
  have aux_sym_6438 : ∀ τ, (s τ a)⁻¹ ∈ aux_sym_7508 v.aux_sym_2268 := fun τ => (map_inv₀ v.ν _).trans_le (by rw [a3, inv_one])
  obtain ⟨m1, M, aux_sym_1112, aux_sym_9946⟩ : aux_sym_3042 ℂ g ∈ (aux_sym_7508 v.aux_sym_2268).matrix ∧ ∃ M ∈ (aux_sym_7508 v.aux_sym_2268).matrix, aux_sym_3042 ℂ g * M = 1 := by
    rw [aux_sym_3042, aux_sym_8244]
    refine List.prod_induction (fun A : aux_sym_5046 D.n ℂ => A ∈ (aux_sym_7508 v.aux_sym_2268).matrix ∧ ∃ M ∈ (aux_sym_7508 v.aux_sym_2268).matrix, A * M = 1)
      (fun A B ⟨p1, M, p2, aux_sym_838⟩ ⟨aux_sym_1323, M', aux_sym_1492, aux_sym_4257⟩ => ⟨mul_mem p1 aux_sym_1323, M' * M, mul_mem aux_sym_1492 p2, by
        rw [mul_assoc, ← mul_assoc B, aux_sym_4257, one_mul, aux_sym_838]⟩) ⟨one_mem _, 1, one_mem _, one_mul _⟩ (List.forall_mem_map.2 fun τ _ =>
      ⟨aux_mem_lem_1011 t2 (hi _) (a3 τ).le (aux_sym_6438 τ), _, aux_mem_lem_1011 (a := (a : ℂ)⁻¹) t2 (hi (s τ)) (by rw [map_inv₀]; exact aux_sym_6438 τ)
        (by rw [map_inv₀, inv_inv]; exact (a3 τ).le), ?_⟩)
    exact (map_mul (s τ).mapMatrix _ _).symm.trans (by rw [(aux_lem_7313 c.1 a0).2, map_one])
  have key : ∀ b z (k : ℤ), z ≠ 0 → |k| ≤ 1 → aux_sym_3042 ℂ g *ᵥ z = b • z → ad D.L ℂ (aux_sym_260 x (.refl ℂ)) *ᵥ z = (k : ℂ) • z →
      b ∈ K ∧ v.ν (b * aux_sym_8248 k / 2 - 1) < 1 := fun b z k z0 aux_sym_5336 e1 e2 => by
    obtain ⟨u, ⟨u1 : aux_sym_3042 ℂ g *ᵥ u = b • u, aux_sym_10939 : _ *ᵥ u = (k : ℂ) • u⟩, u0, f⟩ := aux_sym_6436 (F := fun τ => ad D.L ℂ (aux_sym_260 x (s τ)))
      (fun τ => complex_eq_lem_272 c.1 _) (fun _ _ => complex_eq_lem_720 c (aux_sym_41 c _) (aux_sym_41 c _)) Finset.univ.toList
      (V := aux_sym_4847 (aux_sym_3042 ℂ g) b ⊓ aux_sym_4847 (ad D.L ℂ (aux_sym_260 x (.refl ℂ))) k) (fun τ w m => ⟨mem_of_complex_lem_169 (complex_eq_lem_184 g1.2.2 g2 _) _ w m.1,
        mem_of_complex_lem_169 (complex_eq_lem_720 c (aux_sym_41 c _) (aux_sym_41 c _)) _ w m.2⟩) ⟨e1, e2⟩ z0
    choose κ h_step_29649 h_step_34223 using fun τ => f τ (Finset.mem_toList.2 (Finset.mem_univ τ))
    rw [aux_sym_3042, aux_sym_8244, Function.comp_def, prod_eq_of_complex_list_lem_5 fun τ => eq_of_complex_lem_941 a (s τ) (h_step_34223 τ), Finset.prod_map_toList] at u1
    obtain rfl := smul_left_injective ℂ u0 u1
    rw [← show aux_sym_260 x (s 1) = aux_sym_260 x (.refl ℂ) from funext fun i => hs 1 ⟨_, mul_mem aux_sym_2360 (aux_sym_4128 i)⟩, h_step_34223] at aux_sym_10939
    obtain rfl := Int.cast_injective (smul_left_injective ℂ u0 aux_sym_10939)
    simp only [hs]
    refine ⟨prod_mem fun τ _ => ?_, ?_⟩
    · have := (τ a).2
      obtain e | e | e := aux_sym_10146 (h_step_29649 τ) <;> simp [aux_sym_78, e]
    · rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ 1), mul_assoc, show (((1 : K ≃ₐ[ℚ] K) a : K) : ℂ) = 2 * (a / 2) by
        simp; ring, (aux_lem_24713 v a1 aux_sym_5336).2, mul_left_comm, mul_div_cancel_left₀ _ two_ne_zero]
      exact aux_lt_lem_794 v (Finset.prod_induction _ (fun w => v.ν (w - 1) < 1) (fun _ _ => aux_lt_lem_794 v) (by simp) fun τ m =>
        (aux_lem_24713 v (a2 τ (Finset.ne_of_mem_erase m)) (h_step_29649 τ)).1) (aux_lem_24713 v a1 aux_sym_5336).1
  have ex : ∀ b ∈ aux_sym_638 g, b ∈ K ∧ ∃ k, |k| ≤ 1 ∧ v.ν (b * aux_sym_8248 k / 2 - 1) < 1 := fun b m =>
    let ⟨_, z0, e⟩ := aux_lem_29810.1 m
    let ⟨u, u1, u0, k, aux_sym_5336, aux_sym_5555⟩ := aux_lem_305 (complex_eq_lem_272 c.1 _) (mem_of_complex_lem_169 (complex_eq_lem_184 g1.2.2 g2 (.refl ℂ)) b) e z0
    (key b u k u0 aux_sym_5336 u1 aux_sym_5555).imp_right fun w => ⟨k, aux_sym_5336, w⟩
  refine ⟨g, aux_lem_12350 v c.1 g1 g2 m1 aux_sym_1112 aux_sym_9946, g2,
    fun b => Classical.epsilon fun k => |k| ≤ 1 ∧ v.ν (b * aux_sym_8248 k / 2 - 1) < 1, fun z b => wt (complex_eq_lem_272 c.1 (.refl ℂ))
      (complex_eq_lem_184 g1.2.2 g2 _) fun u k u0 aux_sym_5336 e1 e2 => ?_, fun b m => ⟨o.2 b (ex b m).1, fun b' m' => ?_⟩⟩
  · have := Classical.epsilon_spec (ex b (aux_lem_29810.2 ⟨u, u0, e1⟩)).2
    exact aux_eq_lem_7455 v aux_sym_8279 aux_sym_5336 this.1 (key b u k u0 aux_sym_5336 e1 e2).2 this.2 (by simp)
  · have := Classical.epsilon_spec (ex b m).2
    have t' := Classical.epsilon_spec (ex b' m').2
    exact aux_eq_lem_7455 v aux_sym_8279 this.1 t'.1 this.2 t'.2
end aux_sym_6671.aux_sym_10271

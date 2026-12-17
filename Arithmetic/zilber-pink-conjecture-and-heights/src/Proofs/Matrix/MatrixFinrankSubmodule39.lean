import Proofs.IntermediateField.IntermediateFieldMatrixDetEq6
import Proofs.Matrix.MatrixFinrankSubmodule49
import Proofs.IntermediateField.IntermediateFieldMatrixSubmoduleIff3

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.AuxNs6498.AuxNs6648
open Matrix LieAlgebra LieModule LieSubalgebra aux_sym_6671.LT aux_sym_6671.LT.A aux_sym_6671.Lie aux_sym_6671.L Complex
open Module (finrank finBasis)
open Top (aux_sym_6424)
variable {n r : ℕ} {L : MatrixSumStruct n} {J : aux_sym_3583 n ℝ} {E : aux_sym_6424} {A : Matrix (Fin r) (Fin r) ℤ} {U : aux_sym_5898 n} {V : Submodule ℂ (aux_sym_3583 n ℂ)}
  {s : Set (aux_sym_3583 n ℂ)} {t x y : aux_sym_3583 n ℂ} {v : Fin r → ℤ} {σ : aux_sym_5908}

def aux_sym_816 (V : Submodule ℂ (aux_sym_3583 n ℂ)) : aux_sym_5898 n := (V.restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℂ).compLeft _)
def AuxNs3073 (V : Submodule ℂ (aux_sym_3583 n ℂ)) : Prop := ∀ σ, ∀ v ∈ V, S σ v ∈ V
theorem aux_lem_4604 : aux_sym_13 U ≤ V ↔ ∀ u ∈ U, LT.A.aux_decl_38 u ∈ V := Submodule.span_le.trans Set.image_subset_iff
theorem aux_sym_8779 {u} : LT.A.aux_decl_38 u ∈ aux_sym_13 U ↔ u ∈ U := (aux_lem_1289 (y := aux_sym_8218 u)).trans aux_iff_lem_1369
theorem aux_lem_9387 {U' : aux_sym_5898 n} (h : ∀ u ∈ U, ∀ w ∈ U', B L (LT.A.aux_decl_38 u) (LT.A.aux_decl_38 w) ∈ V) (a : x ∈ aux_sym_13 U) (b : y ∈ aux_sym_13 U') : B L x y ∈ V :=
  aux_iff_lem_929.1 (aux_lem_4604.2 (fun u c => aux_iff_lem_929.2 fun _ d => aux_lem_4604 (V := V.comap (B L (LT.A.aux_decl_38 u))).2 (h u c) d) a) y b
theorem aux_eq_lem_11059 (a2 : aux_sym_9078.F.ringHomSubfieldComplexDef_3) (h : AuxNs3073 V) : aux_sym_13 (aux_sym_816 V) = V := by
  classical
  refine le_antisymm (aux_lem_4604.2 fun _ m => m) fun v m => ?_
  suffices k : ∀ s : Finset (Fin n), ∀ v ∈ V, (∀ i ∉ s, v i = 0) → v ∈ aux_sym_13 (aux_sym_816 V) from k Finset.univ v m (by simp)
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
    intro v m z
    have e : ∀ k ∈ s, ∀ w ∈ V, (∀ i ∉ s, w i = 0) → w k = 0 → w ∈ aux_sym_13 (aux_sym_816 V) := fun k a w b c d =>
      ih _ (Finset.erase_ssubset a) w b fun i t => (eq_or_ne i k).elim (· ▸ d) fun q => c i fun u => t (Finset.mem_erase.2 ⟨q, u⟩)
    obtain rfl | v0 := eq_or_ne v 0
    · exact zero_mem _
    obtain ⟨w, aux_sym_6643, aux_sym_3055, aux_sym_2416, aux_sym_9490⟩ : ∃ w, w ≠ 0 ∧ w ∈ V ∧ (∀ i ∉ s, w i = 0) ∧ w ∈ aux_sym_13 (aux_sym_816 V) := by
      by_contra! c
      obtain ⟨k, a : v k ≠ 0⟩ := Function.ne_iff.1 v0
      have u1 := V.smul_mem (v k)⁻¹ m
      have aux_sym_8753 : ∀ i ∉ s, ((v k)⁻¹ • v) i = 0 := fun i t => by simp [z i t]
      have aux_sym_10939 : ((v k)⁻¹ • v) k = 1 := inv_mul_cancel₀ a
      generalize (v k)⁻¹ • v = u at u1 aux_sym_8753 aux_sym_10939
      have u4 : ∀ σ : aux_sym_5908, ∀ i ∉ s, (S σ u - u) i = 0 := fun σ i t => show σ (u i) - u i = 0 by simp [aux_sym_8753 i t]
      choose q hq using fun i => eq_of_complex_lem_251 a2 (c := u i) fun σ => congrFun (sub_eq_zero.1 (by_contra fun d =>
        c (S σ u - u) d (sub_mem (h σ u u1) u1) (u4 σ) (e k (by_contra fun t => a (z k t)) _ (sub_mem (h σ u u1) u1) (u4 σ)
          (show σ (u k) - u k = 0 by simp [aux_sym_10939])))) i
      obtain rfl : LT.A.aux_decl_38 q = u := funext hq
      exact c _ (fun d => by simp [d] at aux_sym_10939) u1 aux_sym_8753 (aux_sym_8779.2 u1)
    obtain ⟨k, a : w k ≠ 0⟩ := Function.ne_iff.1 aux_sym_6643
    simpa using add_mem (e k (by_contra fun t => a (aux_sym_2416 k t)) _ (sub_mem m (V.smul_mem (v k / w k) aux_sym_3055))
      (fun i t => by simp [z i t, aux_sym_2416 i t]) (by simp [a])) (Submodule.smul_mem _ (v k / w k) aux_sym_9490)
theorem finrank_complex_eq_lem_9 : finrank ℂ (aux_sym_13 U) = finrank ℚ U := by
  have b := finBasis ℚ U
  have e : aux_sym_13 U = Submodule.span ℂ (Set.range fun k => LT.A.aux_decl_38 (b k)) := le_antisymm (aux_lem_4604.2 fun x h =>
    (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨fun k => b.repr ⟨x, h⟩ k, funext fun i => by
      simpa [LT.A.aux_decl_38, -Module.Basis.sum_repr] using congrArg (fun z : U => (z.1 i : ℂ)) (b.sum_repr ⟨x, h⟩)⟩)
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun k => aux_sym_8779.2 (b k).2))
  rw [e, finrank_span_eq_card, Fintype.card_fin]
  exact ((linearIndependent_algebraMap_comp_iff (S := ℂ)).2 (b.linearIndependent.map' U.subtype U.ker_subtype) :)
def aux_sym_6407 (s : Set (aux_sym_3583 n ℂ)) : Submodule ℂ (aux_sym_3583 n ℂ) := Submodule.span ℂ {y | ∃ σ, ∃ x ∈ s, S σ x = y}
theorem aux_lem_18765 (h : ∀ σ, ∀ x ∈ s, S σ x ∈ V) : aux_sym_6407 s ≤ V := Submodule.span_le.2 (by rintro _ ⟨σ, x, m, rfl⟩; exact h σ x m)
theorem aux_mem_lem_1939 (σ : aux_sym_5908) (h : x ∈ s) : S σ x ∈ aux_sym_6407 s := Submodule.subset_span ⟨σ, x, h, rfl⟩
theorem aux_lem_25306 : AuxNs3073 (aux_sym_6407 s) := fun σ _ m => aux_lem_18765 (V := (aux_sym_6407 s).comap (S σ)) (fun ρ _ a => aux_mem_lem_1939 (ρ.trans σ) a) m
theorem mem_of_submodule_complex_lem_13 (σ : aux_sym_5908) (h : x ∈ Submodule.span ℂ s) : S σ x ∈ aux_sym_6407 s :=
  aux_lem_25306 σ x (Submodule.span_le.2 (fun _ m => aux_mem_lem_1939 (.refl ℂ) m) h)
theorem mem_of_submodule_linear_map_lem_6 {M : Type} [AddCommGroup M] [Module ℂ M] (f : aux_sym_3583 n ℂ →ₗ[ℂ] M) {N : Submodule ℂ M} {ι : Type} {g : ι → aux_sym_3583 n ℂ}
    (h : ∀ σ i, f (S σ (g i)) ∈ N) (m : y ∈ aux_sym_6407 (Set.range g)) : f y ∈ N :=
  aux_lem_18765 (V := N.comap f) (fun σ => Set.forall_mem_range.2 (h σ)) m
theorem mem_of_submodule_ring_hom_lem {M : Type} [AddCommGroup M] [Module ℂ M] {τ : ℂ →+* ℂ} (f : aux_sym_3583 n ℂ →ₛₗ[τ] M) {N : Submodule ℂ M} {ι : Type}
    {g : ι → aux_sym_3583 n ℂ} (h : ∀ i, f (g i) ∈ N) (m : y ∈ Submodule.span ℂ (Set.range g)) : f y ∈ N :=
  Submodule.span_le (p := N.comap f).2 (Set.range_subset_iff.2 h) m
theorem mem_of_linear_map_complex_lem_3 (f : aux_sym_3583 n ℂ →ₗ[ℂ] aux_sym_3583 n ℂ) (h : ∀ u ∈ U, f (LT.A.aux_decl_38 u) ∈ V) (m : y ∈ aux_sym_13 U) : f y ∈ V := aux_lem_4604 (V := V.comap f).2 h m
theorem aux_iff_lem_1331 {u} : u ∈ aux_sym_816 V ↔ LT.A.aux_decl_38 u ∈ V := Iff.rfl
theorem aux_sym_4150 (h : x = 0) : x ∈ V := h ▸ zero_mem V
theorem aux_eq_zero_lem_612 : LT.A.aux_decl_38 (0 : aux_sym_3583 n ℚ) = 0 := funext fun _ => Rat.cast_zero
theorem mem_of_submodule_complex_lem_8 {U' : Submodule ℂ (aux_sym_3583 n ℂ)} (h : ∀ t ∈ U', ∀ w ∈ V, B L t w ∈ V) : ∀ u ∈ aux_sym_816 U', ∀ w ∈ aux_sym_816 V, aux_sym_6671.ad L ℚ u *ᵥ w ∈ aux_sym_816 V :=
  fun u a w b => (congrArg (· ∈ V) (aux_eq_lem_12169 u w)).mpr (h _ a _ b)
theorem eq_of_complex_lem_834 (σ : aux_sym_5908) (t x : aux_sym_3583 n ℂ) : B L t (S σ x) = S σ (B L (S σ.symm t) x) := by rw [aux_eq_lem_8101, aux_eq_lem_4214]
theorem aux_lem_368 {𝓜 : Set (Fin r → ℤ)} (c : aux_sym_7490 A) (aux_sym_4960 : Aᵀ = A) (r2 : 2 ≤ r) (ne : 𝓜.Nonempty)
    (h : ∀ μ ∈ 𝓜, ∀ l, μ - A *ᵥ Pi.single l (μ l) ∈ 𝓜) (a : AuxNs153 A v) : ∃ μ ∈ 𝓜, Even (v ⬝ᵥ μ) := by
  obtain ⟨i, m, o, rfl⟩ := a
  induction o with
  | s m l _ ih =>
    obtain ⟨μ, a, b⟩ := ih
    refine ⟨_, h μ a l, (congrArg Even ?_).mp b⟩
    rw [← sub_sub, sub_dotProduct (_ - m), dotProduct_sub, dotProduct_mulVec, sub_vecMul, single_one_vecMul]
    simp [c.two, row]; ring
  | z =>
    obtain ⟨j, d, e⟩ : ∃ j, i ≠ j ∧ A i j ≠ 0 := by
      by_contra! k
      have := c.con {i} ⟨i, rfl⟩ fun _ a j b => by_contra fun z => b (a ▸ k j (Ne.symm z))
      have : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.2 r2
      exact Set.singleton_ne_univ i ‹_›
    have e' : A j i = A i j := congrFun₂ aux_sym_4960 i j
    obtain ⟨δ, δ0, p⟩ := c.pos
    have p1 := congrFun₂ p.isHermitian i j
    have p2 := p.dotProduct_mulVec_pos (x := Pi.single i 1 + Pi.single j 1) fun z => by simpa [d] using congrFun z i
    simp [mulVec_add, c.two, e', e] at p1 p2
    replace e : A i j = -1 := by
      have := c.neg i j d
      have : -2 < A i j := by rw [p1] at p2; nlinarith [δ0 j]
      omega
    obtain ⟨μ, a⟩ := ne
    by_contra! k
    have aux_sym_5336 := k _ a
    have aux_sym_5555 := k _ (h _ a j)
    have aux_sym_3657 := k _ (h _ (h _ a i) j)
    simp [e, e', c.two, Int.odd_iff] at aux_sym_5336 aux_sym_5555 aux_sym_3657
    omega

variable (P : AuxNs2409 L J E A U)
abbrev W := aux_sym_5737 L P.e P.f
abbrev aux_sym_231 (i : Fin r) := B L (P.e i) (P.f i)
def aux_sym_9454 (v : Fin r → ℤ) (x : aux_sym_3583 n ℂ) : Prop := x ∈ W P ∧ ∀ i, B L (aux_sym_231 P i) x = ((v ᵥ* A) i : ℂ) • x
theorem aux_lem_26841 (i : Fin r) : aux_sym_9454 P (Pi.single i 1) (P.e i) := ⟨aux_mem_lem_1976 i, fun j => by rw [single_one_vecMul]; exact (aux_sym_9805 P).he i j⟩
include P in
theorem complex_ne_zero_lem_76 (h : v ≠ 0) : ∃ i, ((v ᵥ* A) i : ℂ) ≠ 0 := by_contra fun z => Top.U.det_ne_zero_lem_42 P.aux_sym_1814.1
  (exists_vecMul_eq_zero_iff.1 ⟨v, h, funext fun i => Int.cast_eq_zero (α := ℂ).1 (by_contra fun d => z ⟨i, d⟩)⟩)
variable {P}
theorem aux_sym_9454.tor (h : aux_sym_9454 P v x) {a : Fin r → ℂ} (e : ∀ i, B L t (P.e i) = a i • P.e i) (f : ∀ i, ∃ b : ℂ, B L t (P.f i) = b • P.f i) :
    B L t x = (∑ k, v k * a k) • x := by
  obtain ⟨m, rfl⟩ : ∃ m, A.map (Int.cast : ℤ → ℂ) *ᵥ m = a := ⟨(A.map Int.cast)⁻¹ *ᵥ a, by
    rw [mulVec_mulVec, mul_nonsing_inv _ (by rw [← Int.cast_det]; exact (Int.cast_ne_zero.2 (Top.U.det_ne_zero_lem_42 P.aux_sym_1814.1)).isUnit),
      one_mulVec]⟩
  have k : B L (t - ∑ j, m j • aux_sym_231 P j) x = 0 := aux_iff_lem_929.1 (aux_lem_12184 aux_lem_33340 fun i => by
    obtain ⟨b, f⟩ := f i
    have := aux_sym_7980 (L := L) t (aux_sym_231 P i) (P.e i)
    simp only [aux_sym_7980 t (P.e i), e, f, map_smul, map_add, LinearMap.add_apply, LinearMap.smul_apply, (aux_sym_9805 P).aux_decl_116, smul_smul,
      ← add_smul] at this
    obtain rfl : b = -(A.map (Int.cast : ℤ → ℂ) *ᵥ m) i := by
      linear_combination -(2 : ℂ)⁻¹ * smul_left_injective ℂ ((aux_sym_9805 P).e0 i) this
    simp only [Submodule.mem_bot, map_sub, map_sum, map_smul, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, e, f,
      (aux_sym_9805 P).he, (aux_sym_9805 P).aux_sym_106, smul_smul, ← Finset.sum_smul, ← sub_smul]
    simp [mulVec, dotProduct, mul_comm]) x h.1
  simp only [map_sub, map_sum, map_smul, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, h.2, smul_smul,
    ← Finset.sum_smul, sub_eq_zero] at k
  rw [k]
  simp only [vecMul, mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Finset.mul_sum, map_apply]
  rw [Finset.sum_comm]
  simp only [mul_comm (m _), mul_assoc]
theorem aux_sym_9454.aux_sym_4448 (h : aux_sym_9454 P v x) (cm : aux_sym_3590 E) (σ : aux_sym_5908) : B L (aux_sym_135 J) (S σ x) = (I * (v ⬝ᵥ P.μ σ : ℤ)) • S σ x := by
  rw [eq_of_complex_lem_834, h.tor (a := fun i => σ.symm (I * P.μ σ i)) (fun i => by rw [← aux_eq_lem_4070 σ (P.e i), ← aux_eq_lem_8101, LT.A.aux_sym_4448, eq_of_complex_lem_864])
    fun i => ⟨_, by rw [← aux_eq_lem_4070 σ (P.f i), ← aux_eq_lem_8101, aux_sym_7270 P cm, eq_of_complex_lem_864]⟩, eq_of_complex_lem_864]
  simp [dotProduct, Finset.mul_sum, mul_left_comm]
theorem aux_sym_9454.aux_sym_191 (h : aux_sym_9454 P v x) (a : S σ x ∈ W P) (e : ∀ i, S σ (aux_sym_231 P i) = -aux_sym_231 P i) : aux_sym_9454 P (-v) (S σ x) := ⟨a, fun i => by
  have := congrArg (S σ) (h.2 i)
  rw [aux_eq_lem_8101, e, eq_of_complex_lem_864, map_neg, LinearMap.neg_apply, neg_eq_iff_eq_neg] at this
  rw [this, neg_vecMul, map_intCast, Pi.neg_apply, Int.cast_neg, neg_smul]⟩
theorem aux_sym_9454.aux_sym_4629 (h : aux_sym_9454 P v x) : aux_sym_9454 P (-v) (S aux_sym_4629 x) := h.aux_sym_191 ((aux_sym_9805 P).aux_mem_lem_1005 h.1) (aux_sym_9805 P).aux_sym_76
theorem of_complex_lem_411 (cm : aux_sym_3590 E) (p : LT.A.aux_sym_360 E σ (.refl ℂ)) : (∀ v x, aux_sym_9454 P v x → aux_sym_9454 P v (S σ x)) ∨ ∀ v x, aux_sym_9454 P v x → aux_sym_9454 P (-v) (S σ x) :=
  have i := fun i => ((aux_sym_9805 P).aux_sym_5495 i).aux_sym_1028 (L := L) ((aux_sym_9805 P).aux_sym_2417 i)
  (LT.A.aux_sym_360.aux_sym_105 cm p.symm).imp (fun k v x h => ⟨(aux_sym_9805 P).mem_of_complex_lem_135 cm p h.1, fun j => by
    have := congrArg (S σ) (h.2 j)
    rwa [aux_eq_lem_8101, (i j).congr k, eq_of_complex_lem_864, map_intCast] at this⟩) fun k v x h =>
      h.aux_sym_191 ((aux_sym_9805 P).mem_of_complex_lem_135 cm p h.1) fun j => ((i j).conj (σ := .refl ℂ) k).trans ((aux_sym_9805 P).aux_sym_76 j)
variable (P) in
structure AuxNs2394 (p : aux_sym_5046 n ℂ) : Prop where
  mem : ∀ x, p *ᵥ x ∈ W P
  aux_sym_1126 : ∀ x y, p *ᵥ B L x y = B L x (p *ᵥ y)
  id : ∀ x ∈ W P, p *ᵥ x = x
  line : ∀ v x y, v ≠ 0 → aux_sym_9454 P v x → x ≠ 0 → aux_sym_9454 P v y → ∃ c : ℂ, c • x = y
  span : W P ≤ Submodule.span ℂ (Set.range (aux_sym_231 P) ∪ {x | x ≠ 0 ∧ ∃ v, v ≠ 0 ∧ AuxNs153 A v ∧ aux_sym_9454 P v x})
variable (aux_sym_5952 : J ∈ aux_sym_8060 L)
include aux_sym_5952
theorem aux_sym_676 (id : ∀ x, ∀ y ∈ W P, B L x y ∈ W P) : ∃ p, AuxNs2394 P p := by
  letI := aux_sym_8942 L ℂ
  letI := la L ℂ
  have := aux_lem_29580 L ℂ aux_sym_5952
  let K : LieIdeal ℂ (aux_sym_3583 n ℂ) := { W P with lie_mem := fun h => id _ _ h }
  have := Top.U.complex_lem_168 K
  have t := aux_sym_9805 P
  obtain ⟨H, b, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := Top.U.complex_eq_of_matrix_det_lem (𝔤 := K) (Top.U.det_ne_zero_lem_42 P.aux_sym_1814.1) P.aux_sym_1814.1.two (e := fun i => ⟨P.e i, aux_mem_lem_1976 i⟩)
    (f := fun i => ⟨P.f i, aux_mem_lem_1644 i⟩) (fun i z => t.e0 i (congrArg Subtype.val z)) (fun i j => Subtype.ext (P.rel i j).1)
    (fun i j => Subtype.ext ((t.aux_sym_106 i j).trans (by rw [← Int.cast_neg, Int.cast_smul_eq_zsmul]; rfl)))
    (fun i j d => Subtype.ext (t.aux_sym_2110 i j d)) (eq_top_iff.2 fun x _ => by
      obtain ⟨y, a, e⟩ := aux_le_lem_4531 (W := (LieSubalgebra.map K.incl (lieSpan ℂ K (Set.range (fun i => ⟨P.e i, aux_mem_lem_1976 i⟩) ∪
        Set.range fun i => ⟨P.f i, aux_mem_lem_1644 i⟩))).toSubmodule) (fun _ a _ b => LieSubalgebra.lie_mem _ a b)
        (fun i => ⟨⟨_, subset_lieSpan (.inl ⟨i, rfl⟩), rfl⟩, _, subset_lieSpan (.inr ⟨i, rfl⟩), rfl⟩) x.2
      exact (Subtype.ext e : y = x) ▸ a)
  obtain ⟨p, p1, p2, aux_sym_838⟩ := Top.U.linear_map_complex_eq_lem K
  obtain ⟨ι, _, β, w, hw⟩ := complex_exists_lem_5 b
  have aux_sym_10597 : ∀ i, (b.h i).1 = aux_sym_231 P i := fun i => by rw [← (b.sl2 i).lie_e_f, aux_sym_6691, aux_sym_5404]; rfl
  have hs : ∀ x ∈ H, x.1 ∈ Submodule.span ℂ (Set.range (aux_sym_231 P)) := fun x m => Submodule.span_le
    (p := (Submodule.span ℂ (Set.range (aux_sym_231 P))).comap K.incl.toLinearMap).2
      (Set.range_subset_iff.2 fun i => Submodule.subset_span ⟨i, (aux_sym_10597 i).symm⟩) (b.coe_cartan_eq_span.le m)
  have k : ∀ v x (a : aux_sym_9454 P v x) j, β.repr ⟨x, a.1⟩ j ≠ 0 → w j = v := fun v x a j => hw.wt fun z => Subtype.ext (a.tor
    (fun i => by have := congrArg Subtype.val (b.baseSupp_apply_smul_e i z); rw [aux_sym_6691] at this; exact this.symm) fun i =>
      (Submodule.mem_span_singleton.1 (Submodule.span_le (p := (ℂ ∙ P.f i).comap ((B L).flip (P.f i))).2
        (Set.range_subset_iff.2 fun j => Submodule.mem_span_singleton.2 ⟨_, (t.aux_sym_106 i j).symm⟩) (hs _ z.2))).imp fun _ => Eq.symm)
  refine ⟨LinearMap.toMatrix' p, fun x => ?_, fun x y => ?_, fun x a => ?_, fun v x y v0 a x0 a' => ?_, fun x a =>
    aux_lem_40 β (W := (Submodule.span ℂ _).comap K.incl.toLinearMap) (y := ⟨x, a⟩) fun j _ => ?_⟩
  · rw [LinearMap.toMatrix'_mulVec]; exact (p1 x).1
  · simp only [LinearMap.toMatrix'_mulVec]; exact aux_sym_838 x y
  · rw [LinearMap.toMatrix'_mulVec]; exact p2 x a
  · obtain ⟨j, d⟩ := Finsupp.ne_iff.1 (β.repr.map_ne_zero_iff.2 fun z : (⟨x, a.1⟩ : K) = 0 => x0 (congrArg Subtype.val z))
    have l : ∀ y (a : aux_sym_9454 P v y), ∃ c : ℂ, c • (β j).1 = y := fun y a' => (Submodule.mem_span_singleton.1 (aux_lem_40 β (y := ⟨y, a'.1⟩)
      fun j' d' => hw.inj j j' ((k v x a j d).trans (k v y a' j' d').symm) ((k v x a j d).trans_ne v0) ▸
        Submodule.mem_span_singleton_self _)).imp fun _ => congrArg Subtype.val
    obtain ⟨⟨c, e⟩, c', rfl⟩ := And.intro (l x a) (l y a')
    exact ⟨c' / c, by rw [← e, smul_smul, div_mul_cancel₀ _ (left_ne_zero_of_smul (e.trans_ne x0))]⟩
  · by_cases z : w j = 0
    · exact Submodule.span_mono Set.subset_union_left (hs _ (hw.tor j z))
    refine Submodule.subset_span (.inr ⟨fun d => β.ne_zero j (Subtype.ext d), w j, z, aux_sym_8407 ▸ hw.aux_sym_638 j z, (β j).2, fun i => ?_⟩)
    have := congrArg Subtype.val (hw.aux_sym_7358 (b.h' i) j)
    simp only [b.baseSupp_apply_h', aux_sym_8407] at this
    rw [← aux_sym_10597]
    exact this.trans (congrArg (· • (β j).1) (by simp [vecMul, dotProduct]))
variable {p : aux_sym_5046 n ℂ} (R : AuxNs2394 P p)
include R
theorem AuxNs2394.aux_decl_178 (h : ∀ y ∈ W P, B L x y = 0) : p *ᵥ x = 0 := aux_eq_zero_lem_300 aux_sym_5952 (ext_iff_mulVec.2 fun y => by
  rw [← complex_eq_lem_416, aux_sym_144, ← R.aux_sym_1126, aux_sym_144, mulVec_neg, R.aux_sym_1126, h _ (R.mem y), neg_neg, zero_mulVec])
variable (F : P.aux_sym_142)
include F
theorem AuxNs2394.aux_sym_90 (q : ¬ LT.A.aux_sym_360 E σ (.refl ℂ)) (a : x ∈ W P) : p *ᵥ S σ x = 0 := R.aux_decl_178 aux_sym_5952 fun _ b => (aux_sym_9805 P).aux_sym_1126 F q a b
theorem AuxNs2394.dim (cm : aux_sym_3590 E) : ∃ d : ℕ, ∀ (k : ℕ) (g : Fin k → aux_sym_3583 n ℂ), LinearIndependent ℂ g → (∀ i, g i ∈ W P) →
    (∀ σ, LT.A.aux_sym_360 E σ (.refl ℂ) → ∀ i, S σ (g i) ∈ Submodule.span ℂ (Set.range g)) → finrank ℂ (aux_sym_6407 (Set.range g)) = d * k := by
  obtain ⟨θ, h_step_28617, -, h_step_41897, h_step_18029, T, t1, t2⟩ := aux_sym_734 cm
  refine ⟨T.card, fun k g li m h => ?_⟩
  have e : aux_sym_6407 (Set.range g) = Submodule.span ℂ (Set.range fun q : T × Fin k => S q.1.1 (g q.2)) :=
    le_antisymm (aux_lem_18765 fun σ => Set.forall_mem_range.2 fun i => by
      obtain ⟨τ, a, b⟩ := t1 σ
      rw [← aux_eq_lem_4214 τ (S σ _), aux_eq_lem_10052 τ.symm]
      exact Submodule.span_le (p := (Submodule.span ℂ (Set.range fun q : T × Fin k => S q.1.1 (g q.2))).comap (S τ)).2
        (Set.range_subset_iff.2 fun j => Submodule.subset_span ⟨(⟨τ, a⟩, j), rfl⟩) (h (σ.trans τ.symm)
          (fun u c d => τ.symm_apply_eq.2 (h_step_18029 _ _ b u c d).symm) i))
      (Submodule.span_le.2 (Set.range_subset_iff.2 fun q => aux_mem_lem_1939 _ ⟨_, rfl⟩))
  refine (congrArg (fun V : Submodule ℂ (aux_sym_3583 n ℂ) => finrank ℂ V) e).trans ((finrank_span_eq_card
    (Fintype.linearIndependent_iff.2 fun c z ⟨ρ, i⟩ => ?_)).trans (by simp))
  have := congrArg (fun u => p *ᵥ S ρ.1.symm u) z
  simp only [map_sum, eq_of_complex_lem_864, mulVec_sum, mulVec_smul, map_zero, mulVec_zero, Fintype.sum_prod_type] at this
  rw [Finset.sum_eq_single_of_mem ρ (Finset.mem_univ ρ) fun σ _ d => Finset.sum_eq_zero fun j _ => by
    rw [aux_eq_lem_10052, R.aux_sym_90 aux_sym_5952 F (fun q => d (Subtype.ext (t2 _ σ.2 _ ρ.2 (ρ.1.symm_apply_eq.1 (q θ h_step_28617 h_step_41897))))) (m j), smul_zero]] at this
  simp only [aux_eq_lem_4070, R.id _ (m _)] at this
  exact (map_eq_zero ρ.1.symm).1 (Fintype.linearIndependent_iff.1 li _ this i)
end aux_sym_6671.AuxNs6498.AuxNs6648

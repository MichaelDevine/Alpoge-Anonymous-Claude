import Proofs.NumberField.NumberFieldMatrixFinrank42
import Proofs.IntermediateField.IntermediateFieldMatrixSubmoduleEq5
import Proofs.Matrix.MatrixTendstoNhdsEq4
import Proofs.NumberField.NumberFieldSubmoduleIdeal4
import Proofs.NumberField.NumberFieldMatrixFinrankEq37

namespace aux_sym_5167.aux_sym_10058
open aux_sym_4249

theorem matrix_lem_140 (A : aux_sym_279) (P : Nat.Primes) :
    ∃ r : AuxNs353 A.toAuxStruct53 (A.aux_sym_6286 P) (aux_sym_7243 P), ∀ {ι κ : Type} [Fintype ι] [Fintype κ]
      (t : Matrix κ ι (aux_sym_7243 P)) (S : A.M.Sub ι),
      aux_sym_3844.aux_sym_6360 (M := r.res.M) ((r.red S).map (t.map fun x => x ^ (P : ℕ))) =
          aux_sym_3844.aux_sym_6360 (M := r.res.M) ((r.red S).map t) := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  obtain ⟨r, hr⟩ := matrix_card_exists_lem (K' := aux_sym_7243 P)
      (auxDef_13964 (ZMod P) (auxDef_7195 A P))
  exact ⟨r, fun t S => by simpa only [ZMod.card] using hr t S⟩

noncomputable def auxDef_9502 (A : aux_sym_279) (P : Nat.Primes) :
    AuxNs353 A.toAuxStruct53 (A.aux_sym_6286 P) (aux_sym_7243 P) :=
  (matrix_lem_140 A P).choose

noncomputable def _root_.aux_sym_4249.aux_sym_279.auxDef_12977 (A : aux_sym_279) : aux_sym_279 :=
  { A with
    res := fun P => (auxDef_9502 A P).res
    red := fun P => (auxDef_9502 A P).red
    aux_sym_9838 := fun P => (auxDef_9502 A P).aux_sym_9838
    aux_sym_4630 := fun P => (auxDef_9502 A P).aux_sym_4630
    aux_sym_510 := fun P => (auxDef_9502 A P).aux_sym_510
    aux_sym_1430 := fun P => (auxDef_9502 A P).aux_sym_1430
    aux_sym_8319 := fun P => (auxDef_9502 A P).aux_sym_8319 }

theorem aux_lem_13499 (A : aux_sym_279) : matrixDef_145 A.auxDef_12977 :=
  fun P _ _ _ _ t S => (matrix_lem_140 A P).choose_spec t S

def _root_.aux_sym_4249.AuxNs273.auxDef_12977 {A : aux_sym_279} (d : AuxNs273 A) : AuxNs273 A.auxDef_12977 :=
  { d with }

theorem aux_lem_16742 : auxDef_13781 :=
  fun ⟨A⟩ => ⟨A.auxDef_12977, aux_lem_13499 A⟩

end aux_sym_5167.aux_sym_10058

section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace aux_sym_5167.aux_sym_10058
open aux_sym_4249 AuxStruct26

section Closed
variable (T : aux_sym_223) (n : Type) [Fintype n] [DecidableEq n] [Nonempty n]

theorem aux_sym_223.aux_mem_lem_1195 {ι κ : Type} [Fintype ι] [Fintype κ] (e : κ ≃ ι) {X : T.Sub κ}
    (hX : X ∈ T.C κ) : X.aux_sym_254 (aux_sym_10991 ℤ e) ∈ T.C ι := by
  classical
  rw [← Sub.eq_of_matrix_lem_882 (aux_eq_lem_1272 e) (by simpa using aux_eq_lem_1272 e.symm)]
  exact T.matrix_fld_28 _ X hX

def auxDef_11945 (ι : Type) [Fintype ι] : Sublattice ((T.toAuxStruct26.aux_decl_196 n).Sub ι) where
  carrier := {A | flat A ∈ T.C (ι × n)}
  supClosed' A hA B hB := by
    simp only [Set.mem_ofPred_eq, OrderIso.map_sup]
    exact (T.C _).supClosed hA hB
  infClosed' A hA B hB := by
    simp only [Set.mem_ofPred_eq, OrderIso.map_inf]
    exact (T.C _).infClosed hA hB

def auxDef_12083 (t : ℝ) {ι : Type} [Fintype ι] (A : (T.toAuxStruct26.aux_decl_196 n).Sub ι) : (T.toAuxStruct26.aux_decl_196 n).Sub ι :=
  flat.symm (T.aux_sym_9569 t (flat A))

variable {ι κ : Type} [Fintype ι] [Fintype κ]

omit [DecidableEq n] [Nonempty n] in
theorem aux_iff_lem_379 {A : (T.toAuxStruct26.aux_decl_196 n).Sub ι} : A ∈ auxDef_11945 T n ι ↔ flat A ∈ T.C (ι × n) := Iff.rfl

omit [DecidableEq n] [Nonempty n] in
theorem aux_lem_8693 (t : ℝ) (A : (T.toAuxStruct26.aux_decl_196 n).Sub ι) : flat (auxDef_12083 T n t A) =
    T.aux_sym_9569 t (flat A) :=
  flat.apply_symm_apply _

omit [DecidableEq n] [Nonempty n] in
theorem aux_eq_lem_11539 (t : ℝ) (ι : Type) [Fintype ι] :
    flat (auxDef_12083 T n t ((auxDef_13149 n T.o).pow ι)) = T.aux_sym_9569 t (T.o.pow (ι × n)) := by
  rw [aux_lem_8693, aux_eq_lem_15266]

omit [DecidableEq n] [Nonempty n] in
theorem aux_le_lem_8399 (ι : Type) [Fintype ι] : auxDef_421 T.toAuxStruct262 n ι ≤ auxDef_11945 T n ι :=
  fun _ hA => T.fld_1412 _ hA

omit [DecidableEq n] [Nonempty n] in
theorem aux_mem_lem_686 (ι : Type) [Fintype ι] : ⊥ ∈ auxDef_11945 T n ι := by
  rw [aux_iff_lem_379, OrderIso.map_bot]
  exact T.bot_mem' _

omit [DecidableEq n] [Nonempty n] in
theorem mem_of_matrix_lem_3 (t : Matrix κ ι ℤ) (A : (T.toAuxStruct26.aux_decl_196 n).Sub ι) (hA : A ∈ auxDef_11945 T n ι) :
    A.map t ∈ auxDef_11945 T n κ := by
  rw [aux_iff_lem_379, aux_lem_31348]
  exact T.matrix_fld_28 _ _ hA

omit [DecidableEq n] [Nonempty n] in
theorem mem_of_matrix_lem_52 (t : Matrix κ ι ℤ) (A : (T.toAuxStruct26.aux_decl_196 n).Sub ι) (hA : A ∈ auxDef_11945 T n ι)
    (B : (T.toAuxStruct26.aux_decl_196 n).Sub κ) (hB : B ∈ auxDef_11945 T n κ) : A ⊓ B.aux_sym_254 t ∈ auxDef_11945 T n ι := by
  rw [aux_iff_lem_379, OrderIso.map_inf, eq_of_matrix_lem_597]
  exact T.aux_sym_1331 _ _ hA _ hB

omit [DecidableEq n] [Nonempty n] in
theorem aux_mem_lem_415 (A : (T.toAuxStruct26.aux_decl_196 n).Sub ι) (hA : A ∈ auxDef_11945 T n ι)
    (B : (T.toAuxStruct26.aux_decl_196 n).Sub κ)
    (hB : B ∈ auxDef_11945 T n κ) : A.aux_sym_6126 B ∈ auxDef_11945 T n (ι ⊕ κ) := by
  rw [aux_iff_lem_379, aux_eq_lem_1066]
  exact aux_sym_223.aux_mem_lem_1195 T _ (T.fld_1739 _ hA _ hB)

omit [DecidableEq n] [Nonempty n] in
theorem aux_mem_lem_1464 (t : ℝ) (A : (T.toAuxStruct26.aux_decl_196 n).Sub ι) (hA : A ∈ auxDef_11945 T n ι) :
    auxDef_12083 T n t A ∈ auxDef_11945 T n ι := by
  rw [aux_iff_lem_379, aux_lem_8693]
  exact T.aux_sym_7336 t _ hA

omit [DecidableEq n] [Nonempty n] in
theorem aux_eq_lem_10845 (t : ℝ) (A : auxDef_421 T.toAuxStruct262 n ι) :
    auxDef_12083 T n t A.1 = (auxDef_10719 T.toAuxStruct262 n (-t) ι A).1 := flat.injective <| by
  rw [aux_lem_8693, aux_eq_lem_8105]
  exact T.fld_178 t ⟨flat A.1, A.2⟩

omit [DecidableEq n] [Nonempty n] in
theorem aux_le_lem_5131 (t : ℝ) (ht : 0 ≤ t) (A : (T.toAuxStruct26.aux_decl_196 n).Sub ι) (hA : A ∈ auxDef_11945 T n ι) :
    auxDef_12083 T n t A ≤ A := by
  rw [← flat.le_iff_le, aux_lem_8693]
  exact T.aux_sym_2354 t ht _ hA

omit [DecidableEq n] [Nonempty n] in
theorem aux_lem_14014 (t φ : ℝ) (A : (T.toAuxStruct26.aux_decl_196 n).Sub ι) (hA : A ∈ auxDef_11945 T n ι) :
    auxDef_12083 T n t A ⊔ auxDef_12083 T n φ ((auxDef_13149 n T.o).pow ι) =
      auxDef_12083 T n t (A ⊔ auxDef_12083 T n (φ - t) ((auxDef_13149 n T.o).pow ι)) := flat.injective <| by
  rw [OrderIso.map_sup, aux_lem_8693, aux_eq_lem_11539, aux_lem_8693, OrderIso.map_sup,
      aux_eq_lem_11539]
  exact T.aux_sym_8679 t φ _ hA

omit [DecidableEq n] [Nonempty n] in
theorem aux_mem_lem_2457 (φ : ℝ) (A : (T.toAuxStruct26.aux_decl_196 n).Sub ι) (hA : A ∈ auxDef_11945 T n ι) :
    A ⊔ auxDef_12083 T n φ ((auxDef_13149 n T.o).pow ι) ∈ auxDef_421 T.toAuxStruct262 n ι := by
  rw [aux_iff_lem_961, OrderIso.map_sup, aux_eq_lem_11539]
  exact T.fld_2495 φ _ hA

omit [DecidableEq n] [Nonempty n] in
theorem i_sup_eq_lem_35 (A : (T.toAuxStruct26.aux_decl_196 n).Sub ι) (hA : A ∈ auxDef_11945 T n ι)
    (B : (T.toAuxStruct26.aux_decl_196 n).Sub ι)
    (hB : B ∈ auxDef_11945 T n ι) : ennrealNnrealCardDef T.toAuxStruct328 n A B = ⨆ φ : ℕ, ennrealNnrealCardDef T.toAuxStruct328 n
      (A ⊔ B ⊔ auxDef_12083 T n φ ((auxDef_13149 n T.o).pow ι))
          (B ⊔ auxDef_12083 T n φ ((auxDef_13149 n T.o).pow ι)) := by
  simp only [ennrealNnrealCardDef, OrderIso.map_sup, aux_eq_lem_11539]
  rw [← ENNReal.iSup_div, T.aux_sym_3789 _ hA _ hB]

omit [DecidableEq n] [Nonempty n] in
theorem aux_eq_lem_419 (A : ℕ → (T.toAuxStruct26.aux_decl_196 n).Sub ι) (hA : ∀ k, A k ∈ auxDef_421 T.toAuxStruct262 n ι)
    (h : ∀ k, A k = A (k + 1) ⊔ auxDef_12083 T n k ((auxDef_13149 n T.o).pow ι)) :
    ∃ B ∈ auxDef_11945 T n ι, ∀ k : ℕ, B ⊔ auxDef_12083 T n k ((auxDef_13149 n T.o).pow ι) = A k := by
  obtain ⟨B, hB, hk⟩ := T.limit (fun k => flat (A k)) hA fun k => by
    rw [h k, OrderIso.map_sup, aux_eq_lem_11539]
  refine ⟨flat.symm B, by rw [aux_iff_lem_379, OrderIso.apply_symm_apply]; exact hB, fun k =>
      flat.injective ?_⟩
  rw [OrderIso.map_sup, OrderIso.apply_symm_apply, aux_eq_lem_11539]
  exact hk k

omit [DecidableEq n] in
theorem tendsto_nhds_lem_206 (A : (T.toAuxStruct26.aux_decl_196 n).Sub ι) (hA : A ∈ auxDef_421 T.toAuxStruct262 n ι) :
    Tendsto (fun φ : ℝ => ennrealNnrealCardDef T.toAuxStruct328 n A (auxDef_12083 T n (-φ) ((auxDef_13149 n T.o).pow ι)) +
      ennrealNnrealCardDef T.toAuxStruct328 n (auxDef_12083 T n φ ((auxDef_13149 n T.o).pow ι)) A) atTop (𝓝 0) := by
  simp only [ennrealNnrealCardDef, aux_eq_lem_11539, ← ENNReal.add_div]
  exact (tendsto_nhds_of_filter_lem_7 (n := n)).2 (T.tails _ hA)

def aux_sym_223.aux_decl_196 : aux_sym_223 where
  toAuxStruct262 := AuxStruct262.aux_decl_196 T.toAuxStruct262 n
  C := auxDef_11945 T n
  fld_1412 := aux_le_lem_8399 T n
  bot_mem' := aux_mem_lem_686 T n
  matrix_fld_28 := fun {_ _} [_] [_] t A hA => mem_of_matrix_lem_3 T n t A hA
  aux_sym_1331 := fun {_ _} [_] [_] t A hA B hB => mem_of_matrix_lem_52 T n t A hA B hB
  fld_1739 := fun {_ _} [_] [_] A hA B hB => aux_mem_lem_415 T n A hA B hB
  aux_sym_9569 := auxDef_12083 T n
  aux_sym_7336 := fun t {_} [_] A hA => aux_mem_lem_1464 T n t A hA
  fld_178 := fun t {_} [_] A => aux_eq_lem_10845 T n t A
  aux_sym_2354 := fun t ht {_} [_] A hA => aux_le_lem_5131 T n t ht A hA
  aux_sym_8679 := fun t φ {_} [_] A hA => aux_lem_14014 T n t φ A hA
  fld_2495 := fun φ {_} [_] A hA => aux_mem_lem_2457 T n φ A hA
  aux_sym_3789 := fun {_} [_] A hA B hB => i_sup_eq_lem_35 T n A hA B hB
  limit := fun {_} [_] A hA h => aux_eq_lem_419 T n A hA h
  tails := fun {_} [_] A hA => tendsto_nhds_lem_206 T n A hA

def aux_sym_223.comapDef_11 : AuxNs1018 T (aux_sym_223.aux_decl_196 T n) n where
  e _ _ := flat
  map t S := by rw [eq_of_matrix_lem_142]; exact aux_lem_31348 t S
  comap t S := by rw [eq_of_matrix_lem_142]; exact eq_of_matrix_lem_597 t S
  rel S S' := ennreal_nnreal_eq_lem_3 _
  o ι _ := aux_eq_lem_15266 ι
  mem _ := Iff.rfl
  aux_sym_9569 t _ _ S := aux_lem_8693 T n t S
end Closed

theorem aux_lem_16431 : auxDef_9308 := fun T n _ _ _ => ⟨aux_sym_223.aux_decl_196 T n, ⟨aux_sym_223.comapDef_11 T n⟩⟩

end aux_sym_5167.aux_sym_10058

end

end

section

open aux_sym_4249
open scoped ENNReal

namespace aux_sym_5167.aux_sym_10058

private theorem aux_eq_lem_13540 {ι κ : Type} (n : Type) [DecidableEq n] (f : κ → ι) :
    matrixDef_199 n (aux_sym_10991 ℤ f) = aux_sym_10991 ℤ (Prod.map f id : κ × n → ι × n) := by
  classical
  ext k i
  obtain ⟨k, j⟩ := k
  obtain ⟨i, j'⟩ := i
  by_cases hj : j = j' <;> by_cases hi : i =
      f k <;> simp [matrixDef_199, aux_sym_10991, Prod.ext_iff, hj, hi, eq_comm]

private theorem aux_lem_32592 {M : AuxStruct26 ℤ} {ι κ n : Type} [Fintype ι] [Fintype κ] [Fintype n]
    [DecidableEq n] (X : M.Sub (ι × n)) (Y : M.Sub (κ × n)) :
    X.aux_sym_254 (matrixDef_199 n (aux_sym_10991 ℤ Sum.inl)) ⊓ Y.aux_sym_254 (matrixDef_199 n (aux_sym_10991 ℤ Sum.inr)) =
      (X.aux_sym_6126 Y).map (aux_sym_10991 ℤ (Equiv.sumProdDistrib ι κ n)) := by
  rw [aux_eq_lem_13540, aux_eq_lem_13540]
  ext y
  simp only [AuxStruct26.Sub.aux_eq_lem_33, Submodule.mem_inf, AuxStruct26.Sub.aux_iff_lem_777, AuxStruct26.Sub.aux_iff_lem_1537,
      AuxStruct26.Sub.aux_iff_lem_1132]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨y ∘ (Equiv.sumProdDistrib ι κ n).symm, ⟨h1, h2⟩, funext fun p => by simp⟩
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
    exact ⟨h1, h2⟩

section Power
variable {T T' : aux_sym_223} {n : Type} [Fintype n] [DecidableEq n] (h : AuxNs1018 T T' n)
  (a : T.AuxStruct247 (aux_sym_4202 aux_sym_247))

private def auxDef_14077 (g : aux_sym_4202 aux_sym_247) {ι : Type} [Fintype ι] (S : T'.Sub ι) : T'.Sub ι :=
  (h.e ι).symm (a.app g (h.e ι S))

private theorem aux_eq_lem_9864 (g : aux_sym_4202 aux_sym_247) {ι : Type} [Fintype ι] (S : T'.Sub ι) :
    h.e ι (auxDef_14077 h a g S) = a.app g (h.e ι S) :=
  (h.e ι).apply_symm_apply _

private theorem aux_lem_7366 {ι κ : Type} [Fintype ι] [Fintype κ] (S : T'.Sub ι) (B : T'.Sub κ) :
    h.e (ι ⊕ κ) (S.aux_sym_6126 B) = ((h.e ι S).aux_sym_6126 (h.e κ B)).map
        (aux_sym_10991 ℤ (Equiv.sumProdDistrib ι κ n)) := by
  rw [AuxStruct26.Sub.aux_eq_lem_12568, OrderIso.map_inf, h.comap, h.comap, aux_lem_32592]

end Power

theorem aux_lem_15010 : auxDef_1446 := by
  intro T T' n _ _ _ h a
  have card : (Fintype.card n : ℝ≥0∞) ≠ 0 := by simp [Fintype.card_ne_zero]
  have hC : ∀ {ι : Type} [Fintype ι] {S : T'.Sub ι}, S ∈ T'.C ι → h.e ι S ∈ T.C (ι × n) :=
    fun hS => (h.mem _).1 hS
  refine ⟨{
    app := auxDef_14077 h a
    mem := ?_, one := ?_, mul := ?_, rel := ?_, o := ?_, sup := ?_, map := ?_, aux_sym_1331 := ?_,
    aux_sym_6126 := ?_, aux_sym_9569 := ?_ }, fun g ι _ S => aux_eq_lem_9864 h a g S⟩
  · intro g ι _ S hS
    exact (h.mem _).2 (by rw [aux_eq_lem_9864]; exact a.mem g _ (hC hS))
  · intro ι _ S hS
    apply (h.e ι).injective
    rw [aux_eq_lem_9864, a.one _ (hC hS)]
  · intro g k ι _ S hS
    apply (h.e ι).injective
    simp only [aux_eq_lem_9864]
    exact a.mul g k _ (hC hS)
  · intro g ι _ S hS S' hS'
    have e := h.rel (auxDef_14077 h a g S) (auxDef_14077 h a g S')
    rw [aux_eq_lem_9864, aux_eq_lem_9864, a.rel g _ (hC hS) _ (hC hS'), ← h.rel S S'] at e
    exact (ENNReal.mul_right_inj card (ENNReal.natCast_ne_top _)).1 e
  · intro g ι _
    apply (h.e ι).injective
    rw [aux_eq_lem_9864, h.o, a.o]
  · intro g ι _ S hS S' hS'
    apply (h.e ι).injective
    simp only [aux_eq_lem_9864, OrderIso.map_sup]
    exact a.sup g _ (hC hS) _ (hC hS')
  · intro g ι κ _ _ t S hS
    apply (h.e κ).injective
    simp only [aux_eq_lem_9864, h.map]
    exact a.map g _ _ (hC hS)
  · intro g ι κ _ _ t S hS B hB
    apply (h.e ι).injective
    simp only [aux_eq_lem_9864, OrderIso.map_inf, h.comap]
    exact a.aux_sym_1331 g _ _ (hC hS) _ (hC hB)
  · intro g ι κ _ _ S hS B hB
    apply (h.e (ι ⊕ κ)).injective
    simp only [aux_eq_lem_9864, aux_lem_7366]
    rw [a.map g _ _ (T.fld_1739 _ (hC hS) _ (hC hB)), a.aux_sym_6126 g _ (hC hS) _ (hC hB)]
  · intro g t ι _ S hS
    apply (h.e ι).injective
    simp only [aux_eq_lem_9864, h.aux_sym_9569]
    exact a.aux_sym_9569 g t _ (hC hS)

end aux_sym_5167.aux_sym_10058

end

namespace aux_sym_5167.aux_sym_10058
open aux_sym_4249 NumberField Module aux_sym_349

section
variable {A : aux_sym_279} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : AuxNs3692 A.toAuxStruct53 𝔽 ω) {ι : Type} [Fintype ι] [DecidableEq ι] (S : E.B.M.Sub ι)

private theorem aux_eq_zero_lem_2015 (p : Nat.Primes) {x : 𝓞 𝔽} {m : ℤ} (hx : x ≠ 0) (hm : m ≠ 0)
    (aux_sym_6094 : ¬ ((p : ℕ) : ℤ) ∣ m) (hxm : x ∣ (m : 𝓞 𝔽)) :
        A.matrixEnnrealNnrealDef_2 p (matrixDef_164 ω ι x) (E.st.e ι S) = 0 := by
  obtain ⟨y, hy⟩ := hxm
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [mul_zero, Int.cast_eq_zero] at hy
    exact hm hy
  have h := aux_lem_2499 E S p hx hy0
  rw [← hy, finrank_ennreal_lem_2 E S p hm, padicValInt.eq_zero_of_not_dvd aux_sym_6094] at h
  simp only [Nat.cast_zero, zero_mul, ENNReal.ofReal_zero] at h
  exact (add_eq_zero.1 h.symm).1

private theorem aux_lem_26155 (p : Nat.Primes) {x : 𝓞 𝔽} (hx : x ≠ 0) (k : ℕ) :
    A.matrixEnnrealNnrealDef_2 p (matrixDef_164 ω ι (x ^ k)) (E.st.e ι S) =
        k * A.matrixEnnrealNnrealDef_2 p (matrixDef_164 ω ι x) (E.st.e ι S) := by
  induction k with
  | zero =>
    have h := finrank_ennreal_lem_2 E S p (q := 1) one_ne_zero
    simpa using h
  | succ k ih =>
    rw [pow_succ, aux_lem_2499 E S p (pow_ne_zero k hx) hx, ih]
    push_cast
    ring
end

theorem aux_lem_17686 : auxDef_11319 := by
  intro char aux_sym_4681 A 𝔽 _ _ ω E ℓ ι _ _ S a hS ha
  show A.matrixEnnrealNnrealDef_2 ℓ (matrixDef_164 ω ι a) (E.st.e ι S) = _
  have hw : A.AuxNs457 (E.st.e ι S) := (aux_sym_4681 A 𝔽 ω E).1 ι S hS
  have hℓ : (ℓ : ℕ).Prime := ℓ.2
  have : Fact (ℓ : ℕ).Prime := ⟨hℓ⟩
  have aux_sym_6653 : (0 : ℝ) < finrank ℚ 𝔽 := by exact_mod_cast Module.finrank_pos
  have h_step_40409 : 0 < Real.log (ℓ : ℕ) := Real.log_pos (by exact_mod_cast hℓ.one_lt)
  obtain ⟨h, M, α, β, m, hh, hab, hα, hm, h_step_20545, hβ⟩ := ne_zero_of_prime_lem (ℓ : ℕ) hℓ ha
  have hα0 : α ≠ 0 := by
    rintro rfl
    exact pow_ne_zero h ha (by rw [hab, zero_mul])
  have h_step_45916 : β ≠ 0 := by
    rintro rfl
    exact pow_ne_zero h ha (by rw [hab, mul_zero])
  have tβ := aux_eq_zero_lem_2015 E S ℓ h_step_45916 hm h_step_20545 hβ
  have h_step_5829 : ((ℓ : ℕ) : ℤ) ^ M ≠ 0 := pow_ne_zero _ (by exact_mod_cast hℓ.ne_zero)
  have h_step_48535 : α ∣ ((((ℓ : ℕ) : ℤ) ^ M : ℤ) : 𝓞 𝔽) := by
    push_cast
    exact hα
  have tα : ∀ p : Nat.Primes, p ≠ ℓ → A.matrixEnnrealNnrealDef_2 p (matrixDef_164 ω ι α) (E.st.e ι S) = 0 := by
    intro p hp
    refine aux_eq_zero_lem_2015 E S p hα0 h_step_5829 ?_ h_step_48535
    intro hdvd
    have h' : (p : ℕ) ∣ (ℓ : ℕ) ^ M := by exact_mod_cast hdvd
    exact hp (Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.2 hℓ).1 (p.2.dvd_of_dvd_pow h')))
  have h_step_25345 : Algebra.norm ℤ α ∣ ((ℓ : ℕ) : ℤ) ^ (M * finrank ℚ 𝔽) := by
    obtain ⟨γ, hγ⟩ := h_step_48535
    refine ⟨Algebra.norm ℤ γ, ?_⟩
    rw [← map_mul, ← hγ, ← eq_intCast (algebraMap ℤ (𝓞 𝔽)), Algebra.norm_algebraMap,
        RingOfIntegers.rank,
      pow_mul]
  have h_step_44637 : (Algebra.norm ℤ α).natAbs ∣ (ℓ : ℕ) ^ (M * finrank ℚ 𝔽) := by
    have := Int.natAbs_dvd_natAbs.2 h_step_25345
    rwa [Int.natAbs_pow, Int.natAbs_natCast] at this
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hℓ).1 h_step_44637
  have h_step_1659 : padicValInt (ℓ : ℕ) (Algebra.norm ℤ α) = j := by
    rw [padicValInt, hj, padicValNat.prime_pow]
  have h_step_25223 : |((Algebra.norm ℤ α : ℤ) : ℝ)| = ((ℓ : ℕ) : ℝ) ^ j := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, hj]
    push_cast
    rfl
  have h_step_34304 : aux_sym_4393 α = j * Real.log (ℓ : ℕ) / finrank ℚ 𝔽 := by
    rw [aux_sym_4393, aux_sym_17, h_step_25223, max_eq_right (one_le_pow₀ (by exact_mod_cast hℓ.one_lt.le)),
        Real.log_pow]
  have hτ := finrank_eq_lem_42 E S char hw hα0
  rw [aux_sym_279.aux_sym_358, tsum_eq_single ℓ (fun p
      hp => by rw [aux_sym_279.eq_of_matrix_lem_838, tα p hp, ENNReal.toReal_zero, mul_zero]),
    aux_sym_279.eq_of_matrix_lem_838, h_step_34304] at hτ
  have hα' : (A.matrixEnnrealNnrealDef_2 ℓ (matrixDef_164 ω ι α) (E.st.e ι S)).toReal = j * aux_sym_3844.aux_sym_6360 S := by
    field_simp at hτ
    nlinarith [hτ]
  have aux_sym_5406 := aux_lem_26155 E S ℓ ha h
  rw [hab, aux_lem_2499 E S ℓ hα0 h_step_45916, tβ, add_zero] at aux_sym_5406
  have h_step_38824 : (h : ℝ) * (A.matrixEnnrealNnrealDef_2 ℓ (matrixDef_164 ω ι a) (E.st.e ι S)).toReal = j * aux_sym_3844.aux_sym_6360 S := by
    rw [← hα', aux_sym_5406, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  have h_step_11470 : ¬ ((ℓ : ℕ) : ℤ) ∣ Algebra.norm ℤ β := by
    intro hdvd
    obtain ⟨γ, hγ⟩ := hβ
    have h1 : Algebra.norm ℤ β ∣ m ^ finrank ℚ 𝔽 := by
      refine ⟨Algebra.norm ℤ γ, ?_⟩
      rw [← map_mul, ← hγ, ← eq_intCast (algebraMap ℤ (𝓞 𝔽)), Algebra.norm_algebraMap,
          RingOfIntegers.rank]
    exact h_step_20545 ((Nat.prime_iff_prime_int.mp hℓ).dvd_of_dvd_pow (hdvd.trans h1))
  have h_step_2520 : Algebra.norm ℤ a ≠ 0 := Algebra.norm_ne_zero_iff.2 ha
  have aux_sym_6589 : h * padicValInt (ℓ : ℕ) (Algebra.norm ℤ a) = j := by
    have e := congrArg (fun z => padicValInt (ℓ : ℕ) (Algebra.norm ℤ z)) hab
    simp only [map_mul, map_pow] at e
    rw [padicValInt.mul (Algebra.norm_ne_zero_iff.2 hα0) (Algebra.norm_ne_zero_iff.2 h_step_45916), h_step_1659,
      padicValInt.eq_zero_of_not_dvd h_step_11470, add_zero, padicValInt, Int.natAbs_pow,
      padicValNat.pow] at e
    rw [← e]
    rfl
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have key : (A.matrixEnnrealNnrealDef_2 ℓ (matrixDef_164 ω ι a) (E.st.e ι S)).toReal =
      padicValInt (ℓ : ℕ) (Algebra.norm ℤ a) * aux_sym_3844.aux_sym_6360 S := by
    have hv' : (h : ℝ) * padicValInt (ℓ : ℕ) (Algebra.norm ℤ a) = j := by exact_mod_cast aux_sym_6589
    apply mul_left_cancel₀ hh'.ne'
    rw [h_step_38824, ← hv']
    ring
  rw [← key, ENNReal.ofReal_toReal (aux_ne_lem_130 E S hw ℓ a)]

end aux_sym_5167.aux_sym_10058

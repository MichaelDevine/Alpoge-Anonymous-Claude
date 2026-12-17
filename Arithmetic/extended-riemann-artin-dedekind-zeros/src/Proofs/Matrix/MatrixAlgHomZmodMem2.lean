module
public import Proofs.General.AuxModule49
public import Proofs.Matrix.MatrixEnnrealNnreal17
public import Proofs.Matrix.MatrixTendstoNhdsDefs5
import Proofs.Matrix.MatrixEnnrealCardLe2

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open AuxStruct26 AuxStruct26.Sub

namespace MatrixAlgHomNs2
variable {T : aux_sym_223} {ι κ : Type} [Fintype ι] [Fintype κ]

abbrev low (T : aux_sym_223) (ι : Type) [Fintype ι] : T.Sub ι := T.aux_sym_9569 1 (T.o.pow ι)

theorem aux_mem_lem_1745 : low T ι ∈ T.C ι := T.aux_sym_7336 1 _ aux_sym_223.aux_mem_lem_2553
theorem aux_sym_7602 : low T ι ≤ T.o.pow ι := T.aux_sym_2354 1 zero_le_one _ aux_sym_223.aux_mem_lem_2553
theorem aux_sym_2712 : T.o ∈ T.C Unit := aux_sym_223.aux_eq_lem_16223 T.o ▸ aux_sym_223.aux_mem_lem_2553
theorem aux_eq_lem_4301 : low T ι = (T.aux_sym_9569 1 T.o).pow ι := aux_sym_223.aux_lem_31648 1 aux_sym_2712
theorem le_of_matrix_lem_175 (t : Matrix κ ι ℤ) : (low T ι).map t ≤ low T κ := by
  rw [aux_eq_lem_4301, aux_eq_lem_4301]
  exact le_of_matrix_lem_94 t _
theorem aux_eq_lem_8350 : low T (ι ⊕ κ) = (low T ι).aux_sym_6126 (low T κ) := by
  rw [aux_eq_lem_4301, aux_eq_lem_4301, aux_eq_lem_4301, aux_eq_lem_568]
theorem aux_ne_lem_113 {S : T.Sub ι} (ho : S ≤ T.o.pow ι) : T.rel S (low T ι) ≠ ∞ :=
  ne_top_of_le_ne_top (T.fin _ (aux_sym_223.aux_mem_lem_1060 1 (T.aux_sym_2712 ι))).2 (T.aux_le_lem_5168 ho _)
theorem le_of_matrix_lem_27 (t : Matrix κ ι ℤ) {S : T.Sub ι} (ho : S ≤ T.o.pow ι) : S.map t ≤ T.o.pow κ :=
  (aux_lem_91 t ho).trans (le_of_matrix_lem_94 t _)
theorem aux_le_lem_3833 {S : T.Sub ι} {B : T.Sub κ} (ho : S ≤ T.o.pow ι) (ho' : B ≤ T.o.pow κ) :
    S.aux_sym_6126 B ≤ T.o.pow (ι ⊕ κ) :=
  (aux_le_lem_2000 ho ho').trans_eq (aux_eq_lem_568 _).symm
theorem aux_mem_lem_1058 {S : T.Sub ι} (hS : S ∈ T.C ι) : T.aux_sym_3054 1 S ∈ T.C ι := (T.C ι).sup_mem hS aux_mem_lem_1745
theorem aux_lem_28334 {S : T.Sub ι} (ho : S ≤ T.o.pow ι) : T.aux_sym_3054 1 S ≤ T.o.pow ι := sup_le ho aux_sym_7602
theorem aux_eq_lem_6432 {S : T.Sub ι} (h : low T ι ≤ S) : T.aux_sym_3054 1 S = S := sup_eq_left.2 h

omit [Fintype ι] [Fintype κ] in
private theorem eq_of_matrix_lem_718 (t : Matrix κ ι ℤ) : aux_sym_9362 ℤ t = t := Matrix.ext fun _ _ => by simp [aux_sym_9362]

omit [Fintype ι] [Fintype κ] in
private theorem alg_hom_eq_of_matrix_lem_13 {R : Type} [CommRing R] (t : Matrix κ ι ℤ) :
    (aux_sym_9362 ℤ t).map (algebraMap ℤ R) = aux_sym_9362 R t := Matrix.ext fun _ _ => by simp [aux_sym_9362]

structure Lift (T : aux_sym_223) (R : Type) [CommRing R] where
  M : aux_sym_3844.{0} R
  above : ∀ {ι : Type} [Fintype ι], M.Sub ι ↪o T.Sub ι
  range : ∀ {ι} [Fintype ι] (S : T.Sub ι), (∃ X, above X = S) ↔ S ∈ T.C ι ∧ low T ι ≤ S ∧ S ≤ T.o.pow ι
  aux_sym_6360 : ∀ {ι} [Fintype ι] (X : M.Sub ι), aux_sym_3844.aux_sym_6360 X = T.aux_sym_332 (above X)
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (X : M.Sub ι),
    above (X.map (aux_sym_9362 R t)) = (above X).map t ⊔ low T κ
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (X : M.Sub κ),
    above (X.aux_sym_254 (aux_sym_9362 R t)) = (above X).aux_sym_254 t ⊓ T.o.pow ι

namespace Lift
variable {R : Type} [CommRing R] (l : Lift T R)

theorem aux_sym_208 (X : l.M.Sub ι) : l.above X ∈ T.C ι := ((l.range _).1 ⟨X, rfl⟩).1
theorem aux_sym_7602 (X : l.M.Sub ι) : low T ι ≤ l.above X := ((l.range _).1 ⟨X, rfl⟩).2.1
theorem aux_le_lem_7226 (X : l.M.Sub ι) : l.above X ≤ T.o.pow ι := ((l.range _).1 ⟨X, rfl⟩).2.2
theorem aux_eq_lem_7394 : l.above (⊤ : l.M.Sub ι) = T.o.pow ι := by
  obtain ⟨X, e⟩ := (l.range (T.o.pow ι)).2 ⟨aux_sym_223.aux_mem_lem_2553, MatrixAlgHomNs2.aux_sym_7602, le_rfl⟩
  refine (l.aux_le_lem_7226 ⊤).antisymm ?_
  rw [← e]
  exact l.above.monotone le_top
theorem aux_eq_lem_9106 : l.above (⊥ : l.M.Sub ι) = low T ι := by
  obtain ⟨X, e⟩ := (l.range (low T ι)).2 ⟨aux_mem_lem_1745, le_rfl, MatrixAlgHomNs2.aux_sym_7602⟩
  refine le_antisymm ?_ (l.aux_sym_7602 ⊥)
  rw [← e]
  exact l.above.monotone bot_le
theorem aux_eq_lem_13751 (X Y : l.M.Sub ι) : l.above (X ⊔ Y) = l.above X ⊔ l.above Y := by
  obtain ⟨Z, e⟩ := (l.range _).2 ⟨(T.C ι).sup_mem (l.aux_sym_208 X) (l.aux_sym_208 Y), le_sup_of_le_left (l.aux_sym_7602 X),
    sup_le (l.aux_le_lem_7226 X) (l.aux_le_lem_7226 Y)⟩
  refine le_antisymm ?_ (sup_le (l.above.monotone le_sup_left) (l.above.monotone le_sup_right))
  rw [← e]
  exact l.above.monotone (sup_le (l.above.le_iff_le.1 (e ▸ le_sup_left)) (l.above.le_iff_le.1 (e ▸ le_sup_right)))
theorem aux_eq_lem_12681 (X Y : l.M.Sub ι) : l.above (X ⊓ Y) = l.above X ⊓ l.above Y := by
  obtain ⟨Z, e⟩ := (l.range _).2 ⟨(T.C ι).inf_mem (l.aux_sym_208 X) (l.aux_sym_208 Y), le_inf (l.aux_sym_7602 X) (l.aux_sym_7602 Y),
    inf_le_of_left_le (l.aux_le_lem_7226 X)⟩
  refine le_antisymm (le_inf (l.above.monotone inf_le_left) (l.above.monotone inf_le_right)) ?_
  rw [← e]
  exact l.above.monotone (le_inf (l.above.le_iff_le.1 (e ▸ inf_le_left)) (l.above.le_iff_le.1 (e ▸ inf_le_right)))
theorem aux_eq_lem_1281 (X : l.M.Sub ι) (Y : l.M.Sub κ) :
    l.above (X.aux_sym_6126 Y : l.M.Sub (ι ⊕ κ)) = (l.above X).aux_sym_6126 (l.above Y) := by
  have hs : ∀ {α β : Type} (f : α → β), aux_sym_9362 R (aux_sym_10991 ℤ f) = aux_sym_10991 R f := fun f =>
    Matrix.ext fun _ _ => by simp only [aux_sym_9362, aux_sym_10991, Matrix.map_apply]; split_ifs <;> simp
  rw [aux_eq_lem_12568, ← hs, ← hs, l.aux_eq_lem_12681, l.comap, l.comap, inf_inf_inf_comm, inf_idem, aux_eq_lem_12568,
    inf_eq_left.2 (aux_eq_lem_12568 (l.above X) (l.above Y) ▸ aux_le_lem_3833 (l.aux_le_lem_7226 X) (l.aux_le_lem_7226 Y))]
theorem aux_sym_127 : l.M.aux_sym_127 = 1 := by
  rw [aux_sym_3844.aux_sym_127, l.aux_sym_6360, l.aux_eq_lem_7394, aux_sym_223.aux_lem_29874.2]
  simp

def aux_sym_4025 (l : Lift T ℤ) {N : aux_sym_3844.{0} R} (B : aux_sym_3844.AuxNs1824 l.M N) : Lift T R where
  M := N
  above := (B.app _).symm.toOrderEmbedding.trans l.above
  range S := ⟨fun ⟨X, e⟩ => (l.range S).1 ⟨_, e⟩, fun h => let ⟨X, e⟩ := (l.range S).2 h
    ⟨B.app _ X, by simpa using e⟩⟩
  aux_sym_6360 X := by
    have e := B.fld_2093 _ ((B.app _).symm X)
    rw [OrderIso.apply_symm_apply] at e
    exact e.trans (l.aux_sym_6360 _)
  map t X := by
    have e := B.aux_sym_2216 (aux_sym_9362 ℤ t) ((B.app _).symm X)
    rw [OrderIso.apply_symm_apply, alg_hom_eq_of_matrix_lem_13] at e
    simp only [RelEmbedding.coe_trans, Function.comp_apply, OrderIso.coe_toOrderEmbedding, ← e,
      OrderIso.symm_apply_apply, l.map]
  comap t X := by
    have e := B.matrix_fld_24 (aux_sym_9362 ℤ t) ((B.app _).symm X)
    rw [OrderIso.apply_symm_apply, alg_hom_eq_of_matrix_lem_13] at e
    simp only [RelEmbedding.coe_trans, Function.comp_apply, OrderIso.coe_toOrderEmbedding, ← e,
      OrderIso.symm_apply_apply, l.comap]
end Lift

theorem aux_le_lem_4646 : T.aux_sym_9569 1 T.o ≤ T.o := T.aux_sym_2354 1 zero_le_one _ aux_sym_2712
theorem aux_ne_lem_189 : T.rel T.o (T.aux_sym_9569 1 T.o) ≠ ∞ := by
  have h := aux_ne_lem_113 (T := T) (S := T.o.pow Unit) le_rfl
  rwa [aux_eq_lem_4301, aux_sym_223.aux_eq_lem_16223, aux_sym_223.aux_eq_lem_16223] at h

abbrev aux_sym_21 (T : aux_sym_223) : aux_sym_3844.{0} ℤ := T.toAuxStruct328.aux_sym_273 T.o (T.aux_sym_9569 1 T.o) aux_le_lem_4646 aux_ne_lem_189

def AuxNs334 : (aux_sym_21 T).Sub ι ↪o T.Sub ι :=
  OrderEmbedding.ofMapLEIff (fun X => (AuxNs1697.up ι).symm (AuxStruct328.lift X)) fun _ _ =>
    (AuxNs1697.up ι).symm.le_iff_le.trans AuxStruct328.aux_lem_239

theorem aux_eq_lem_3498 (X : (aux_sym_21 T).Sub ι) : AuxNs1697.up ι (AuxNs334 X) = AuxStruct328.lift X :=
  (AuxNs1697.up ι).apply_symm_apply _
theorem aux_eq_lem_3828 (X Y : (aux_sym_21 T).Sub ι) : AuxNs334 (X ⊓ Y) = AuxNs334 X ⊓ AuxNs334 Y :=
  (AuxNs1697.up ι).injective (by rw [OrderIso.map_inf, aux_eq_lem_3498, aux_eq_lem_3498, aux_eq_lem_3498, AuxStruct328.aux_lem_275])
theorem aux_eq_lem_7827 (X Y : (aux_sym_21 T).Sub ι) : AuxNs334 (X ⊔ Y) = AuxNs334 X ⊔ AuxNs334 Y :=
  (AuxNs1697.up ι).injective (by rw [OrderIso.map_sup, aux_eq_lem_3498, aux_eq_lem_3498, aux_eq_lem_3498, AuxStruct328.aux_eq_lem_137])
theorem aux_eq_lem_12819 : AuxNs334 (⊥ : (aux_sym_21 T).Sub ι) = low T ι :=
  (AuxNs1697.up ι).injective (by rw [aux_eq_lem_3498, AuxStruct328.aux_eq_lem_192, aux_eq_lem_4301, AuxNs1697.aux_lem_23716])
theorem aux_eq_lem_9540 : AuxNs334 (⊤ : (aux_sym_21 T).Sub ι) = T.o.pow ι :=
  (AuxNs1697.up ι).injective (by rw [aux_eq_lem_3498, AuxStruct328.aux_lem_232, AuxNs1697.aux_lem_23716])
theorem eq_of_matrix_lem_156 (t : Matrix κ ι ℤ) (X : (aux_sym_21 T).Sub ι) :
    AuxNs334 (X.map t : (aux_sym_21 T).Sub κ) = (AuxNs334 X).map t ⊔ low T κ :=
  (AuxNs1697.up κ).injective (by
    rw [aux_eq_lem_3498, AuxStruct328.aux_lem_116, OrderIso.map_sup, AuxNs1697.aux_eq_lem_6579, aux_eq_lem_3498, aux_eq_lem_4301, AuxNs1697.aux_lem_23716])
theorem eq_of_matrix_lem_777 (t : Matrix κ ι ℤ) (X : (aux_sym_21 T).Sub κ) :
    AuxNs334 (X.aux_sym_254 t : (aux_sym_21 T).Sub ι) = (AuxNs334 X).aux_sym_254 t ⊓ T.o.pow ι :=
  (AuxNs1697.up ι).injective (by
    rw [aux_eq_lem_3498, AuxStruct328.of_matrix_lem_263, OrderIso.map_inf, AuxNs1697.eq_of_matrix_lem_613, aux_eq_lem_3498, AuxNs1697.aux_lem_23716])
theorem aux_eq_lem_15866 (X Y : (aux_sym_21 T).Sub ι) : T.rel (AuxNs334 X) (AuxNs334 Y) = (aux_sym_21 T).rel X Y := by
  rw [← AuxNs1697.aux_eq_lem_4026 T.toAuxStruct318 (AuxNs334 X) (AuxNs334 Y), aux_eq_lem_3498, aux_eq_lem_3498]
  rfl
theorem aux_lem_19667 {S : T.Sub ι} (h : low T ι ≤ S) (ho : S ≤ T.o.pow ι) : ∃ X : (aux_sym_21 T).Sub ι, AuxNs334 X = S := by
  refine ⟨AuxStruct328.aux_sym_81 (M := T.toAuxStruct328) aux_le_lem_4646 aux_ne_lem_189 (AuxNs1697.up ι S), (AuxNs1697.up ι).injective ?_⟩
  rw [aux_eq_lem_3498, AuxStruct328.aux_eq_lem_4415, inf_eq_left.2, sup_eq_left.2]
  · rw [← AuxNs1697.aux_lem_23716, ← aux_eq_lem_4301]
    exact (AuxNs1697.up ι).monotone h
  · rw [← AuxNs1697.aux_lem_23716]
    exact (AuxNs1697.up ι).monotone ho

theorem aux_lem_3201 : AuxNs1105 (M := (aux_sym_21 T).toAuxStruct26) fun ι _ => {X | AuxNs334 X ∈ T.C ι} where
  bot _ _ := by rw [Set.mem_ofPred_eq, aux_eq_lem_12819]; exact aux_mem_lem_1745
  inf hA hB := by rw [Set.mem_ofPred_eq, aux_eq_lem_3828]; exact (T.C _).inf_mem hA hB
  sup hA hB := by rw [Set.mem_ofPred_eq, aux_eq_lem_7827]; exact (T.C _).sup_mem hA hB
  map t _ hA := by rw [Set.mem_ofPred_eq, eq_of_matrix_lem_156]; exact (T.C _).sup_mem (T.matrix_fld_28 t _ hA) aux_mem_lem_1745
  comap t _ hB := by
    rw [Set.mem_ofPred_eq, eq_of_matrix_lem_777, inf_comm]
    exact T.aux_sym_1331 t _ aux_sym_223.aux_mem_lem_2553 _ hB

theorem aux_mem_lem_2787 (ι : Type) [Fintype ι] :
    AuxStruct315.aux_decl_224 (L := (aux_sym_21 T).Sub ι) {X | AuxNs334 X ∈ T.C ι} ⊆ {X | AuxNs334 X ∈ T.C ι} := by
  intro X hX
  choose Y hY hd using fun n : ℕ => hX (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  refine T.fld_1412 ι (T.closed (fun n => AuxNs334 (Y n)) _ (fun n => ?_) ?_)
  · have hw := T.fld_2495 1 _ (hY n)
    rwa [sup_eq_left.2 (aux_eq_lem_12819.symm.trans_le (AuxNs334.monotone bot_le))] at hw
  · have e : ∀ n, ENNReal.ofReal (AuxStruct315.aux_decl_247 X (Y n)) =
        T.rel (AuxNs334 (Y n)) (AuxNs334 X) + T.rel (AuxNs334 X) (AuxNs334 (Y n)) := fun n => by
      rw [aux_eq_lem_15866, aux_eq_lem_15866, aux_sym_3844.ennreal_eq_lem_27, aux_sym_3844.ennreal_eq_lem_27,
        ← ENNReal.ofReal_add (AuxStruct315.aux_le_lem_9282 _ _) (AuxStruct315.aux_le_lem_9282 _ _), AuxStruct315.aux_eq_lem_3486, add_comm]
    have lim := ENNReal.tendsto_ofReal (squeeze_zero (fun n => AuxStruct315.aux_le_lem_7355 X (Y n))
      (fun n => (hd n).le) tendsto_one_div_add_atTop_nhds_zero_nat)
    rw [ENNReal.ofReal_zero] at lim
    exact lim.congr e

theorem aux_lem_477 (T : aux_sym_223) : Nonempty (Lift T ℤ) := by
  let h := aux_lem_3201 (T := T)
  refine ⟨{ M := aux_sym_3844.aux_decl_157 _ (aux_sym_3844.aux_lem_4779 h aux_mem_lem_2787)
            above := OrderEmbedding.ofMapLEIff (fun X => AuxNs334 (h.aux_sym_362.app _ X)) fun _ _ =>
              AuxNs334.le_iff_le.trans ⟨fun l _ hx => l hx, fun l _ hx => l hx⟩
            range := fun S => ⟨?_, ?_⟩
            aux_sym_6360 := fun X => ?_
            map := fun t X => ?_
            comap := fun t X => ?_ }⟩
  · rintro ⟨X, rfl⟩
    refine ⟨h.aux_eq_lem_222.le ⟨X, rfl⟩, ?_, ?_⟩
    · rw [← aux_eq_lem_12819]
      exact AuxNs334.monotone bot_le
    · rw [← aux_eq_lem_9540]
      exact AuxNs334.monotone le_top
  · rintro ⟨hS, hl, ho⟩
    obtain ⟨Y, rfl⟩ := aux_lem_19667 hl ho
    obtain ⟨X, e⟩ := h.aux_eq_lem_222.ge (show Y ∈ {X | AuxNs334 X ∈ T.C _} from hS)
    exact ⟨X, congrArg AuxNs334 e⟩
  · have e := aux_eq_lem_15866 (h.aux_sym_362.app _ X) ⊥
    rw [aux_eq_lem_12819] at e
    show ((aux_sym_21 T).rel (h.aux_sym_362.app _ X) (h.aux_sym_362.app _ ⊥)).toReal = (T.rel (AuxNs334 (h.aux_sym_362.app _ X)) (low T _)).toReal
    rw [e, h.aux_sym_362.aux_sym_7875]
  · show AuxNs334 (h.aux_sym_362.app _ (X.map (aux_sym_9362 ℤ t))) = (AuxNs334 (h.aux_sym_362.app _ X)).map t ⊔ low T _
    rw [h.aux_sym_362.aux_sym_2216, eq_of_matrix_lem_718, eq_of_matrix_lem_156]
  · show AuxNs334 (h.aux_sym_362.app _ (X.aux_sym_254 (aux_sym_9362 ℤ t))) = (AuxNs334 (h.aux_sym_362.app _ X)).aux_sym_254 t ⊓ T.o.pow _
    rw [h.aux_sym_362.matrix_fld_24, eq_of_matrix_lem_718, eq_of_matrix_lem_777]

theorem Lift.matrix_lem_119 (l : Lift T ℤ) (q : ℤ) : l.above (Sub.map (Matrix.of fun _ _ : Unit => q) ⊤) =
    (T.o.pow Unit).map (q • (1 : Matrix Unit Unit ℤ)) ⊔ low T Unit := by
  have e : (Matrix.of fun _ _ : Unit => q) = aux_sym_9362 ℤ (q • (1 : Matrix Unit Unit ℤ)) :=
    Matrix.ext fun i j => by
    cases i
    cases j
    simp only [aux_sym_9362, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Int.cast_id,
      Matrix.of_apply]
  rw [e, l.map, l.aux_eq_lem_7394]

theorem aux_nonempty_lem_5 (h : T.matrixDef_262) : Nonempty (Lift T ℚ) := by
  obtain ⟨l⟩ := aux_lem_477 T
  obtain ⟨N, ⟨B⟩⟩ := aux_sym_3844.exists_of_matrix_lem_9 l.M fun n hn => by
    have aux_sym_1139 : (⊤ : l.M.Sub Unit).map (Matrix.of fun _ _ : Unit => n) = ⊤ := l.above.injective (by
      rw [l.matrix_lem_119, h _ (aux_sym_223.aux_mem_lem_2553 (ι := Unit)) n hn, sup_eq_left.2 MatrixAlgHomNs2.aux_sym_7602, l.aux_eq_lem_7394])
    have split := aux_sym_3844.eq_of_matrix_lem_354 (Matrix.of fun _ _ : Unit => n) (⊤ : l.M.Sub Unit)
    rw [aux_sym_1139, top_inf_eq] at split
    exact (aux_sym_3844.aux_eq_lem_8229 bot_le (by rw [aux_sym_3844.aux_eq_zero_lem_1398]; linarith)).symm
  exact ⟨l.aux_sym_4025 B⟩

theorem zmod_nonempty_of_prime_lem (P : ℕ) [hP : Fact P.Prime] (h : T.AuxNs4 P) : Nonempty (Lift T (ZMod P)) := by
  obtain ⟨l⟩ := aux_lem_477 T
  have hP0 : (P : ℤ) ≠ 0 := Nat.cast_ne_zero.2 hP.out.ne_zero
  obtain ⟨N, ⟨B⟩⟩ := aux_sym_3844.zmod_exists_of_matrix_lem l.M P (l.above.injective (by
    rw [l.matrix_lem_119, h _ (aux_sym_223.aux_mem_lem_2553 (ι := Unit)) _ hP0, padicValInt.self hP.out.one_lt, Nat.cast_one,
      l.aux_eq_lem_9106]
    exact sup_idem _))
  exact ⟨l.aux_sym_4025 B⟩
end MatrixAlgHomNs2

end aux_sym_4249

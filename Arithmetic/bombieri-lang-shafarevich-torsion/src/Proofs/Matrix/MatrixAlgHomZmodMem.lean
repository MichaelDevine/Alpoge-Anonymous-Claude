module

public import Proofs.General.AuxModule49
public import Proofs.Matrix.MatrixEnnrealNnreal6
public import Proofs.Matrix.MatrixTendstoNhdsDefs2
import Proofs.Matrix.MatrixEnnrealCardLe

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
theorem aux_sym_2712 : T.o ∈ T.C Unit := aux_eq_lem_16223 T.o ▸ aux_sym_223.aux_mem_lem_2553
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
    S.aux_sym_6126 B ≤ T.o.pow (ι ⊕ κ) := (aux_le_lem_2000 ho ho').trans (aux_eq_lem_568 _).ge
theorem aux_mem_lem_1058 {S : T.Sub ι} (hS : S ∈ T.C ι) : T.aux_sym_3054 1 S ∈ T.C ι := (T.C ι).sup_mem hS aux_mem_lem_1745
theorem aux_lem_28334 {S : T.Sub ι} (ho : S ≤ T.o.pow ι) : T.aux_sym_3054 1 S ≤ T.o.pow ι := sup_le ho aux_sym_7602
theorem aux_eq_lem_6432 {S : T.Sub ι} (h : low T ι ≤ S) : T.aux_sym_3054 1 S = S := sup_eq_left.2 h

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
  obtain ⟨X, hX⟩ := (l.range (T.o.pow ι)).2 ⟨aux_sym_223.aux_mem_lem_2553, MatrixAlgHomNs2.aux_sym_7602, le_rfl⟩
  exact le_antisymm (l.aux_le_lem_7226 ⊤) (hX ▸ l.above.monotone le_top)
theorem aux_eq_lem_9106 : l.above (⊥ : l.M.Sub ι) = low T ι := by
  obtain ⟨X, hX⟩ := (l.range (low T ι)).2 ⟨aux_mem_lem_1745, le_rfl, MatrixAlgHomNs2.aux_sym_7602⟩
  exact le_antisymm (hX ▸ l.above.monotone bot_le) (l.aux_sym_7602 ⊥)
theorem aux_eq_lem_13751 (X Y : l.M.Sub ι) : l.above (X ⊔ Y) = l.above X ⊔ l.above Y := by
  obtain ⟨Z, aux_sym_5944⟩ := (l.range (l.above X ⊔ l.above Y)).2
    ⟨(T.C ι).sup_mem (l.aux_sym_208 X) (l.aux_sym_208 Y), le_sup_of_le_left (l.aux_sym_7602 X), sup_le (l.aux_le_lem_7226 X) (l.aux_le_lem_7226 Y)⟩
  refine le_antisymm (aux_sym_5944 ▸ l.above.monotone (sup_le ?_ ?_))
    (sup_le (l.above.monotone le_sup_left) (l.above.monotone le_sup_right))
  exacts [l.above.le_iff_le.1 (aux_sym_5944 ▸ le_sup_left), l.above.le_iff_le.1 (aux_sym_5944 ▸ le_sup_right)]
theorem aux_eq_lem_12681 (X Y : l.M.Sub ι) : l.above (X ⊓ Y) = l.above X ⊓ l.above Y := by
  obtain ⟨Z, aux_sym_5944⟩ := (l.range (l.above X ⊓ l.above Y)).2
    ⟨(T.C ι).inf_mem (l.aux_sym_208 X) (l.aux_sym_208 Y), le_inf (l.aux_sym_7602 X) (l.aux_sym_7602 Y), inf_le_of_left_le (l.aux_le_lem_7226 X)⟩
  refine le_antisymm (le_inf (l.above.monotone inf_le_left) (l.above.monotone inf_le_right))
    (aux_sym_5944 ▸ l.above.monotone (le_inf ?_ ?_))
  exacts [l.above.le_iff_le.1 (aux_sym_5944 ▸ inf_le_left), l.above.le_iff_le.1 (aux_sym_5944 ▸ inf_le_right)]
theorem aux_eq_lem_1281 (X : l.M.Sub ι) (Y : l.M.Sub κ) :
    l.above (X.aux_sym_6126 Y : l.M.Sub (ι ⊕ κ)) = (l.above X).aux_sym_6126 (l.above Y) := by
  have cast : ∀ {α β : Type} (f : α → β), aux_sym_10991 R f = aux_sym_9362 R (aux_sym_10991 ℤ f) := fun f =>
    (aux_sym_10754 (Int.castRingHom R) f).symm
  rw [aux_eq_lem_12568, aux_eq_lem_12681, cast, cast, l.comap, l.comap, ← inf_inf_distrib_right, ← aux_eq_lem_12568,
    inf_eq_left.2 (aux_le_lem_3833 (l.aux_le_lem_7226 X) (l.aux_le_lem_7226 Y))]
theorem aux_sym_127 : l.M.aux_sym_127 = 1 := by
  rw [aux_sym_3844.aux_sym_127, l.aux_sym_6360, aux_eq_lem_7394, aux_sym_223.aux_lem_29874.2, Fintype.card_unit, Nat.cast_one]

def aux_sym_4025 (l : Lift T ℤ) {N : aux_sym_3844.{0} R} (B : aux_sym_3844.AuxNs1824 l.M N) : Lift T R where
  M := N
  above := (B.app _).symm.toOrderEmbedding.trans l.above
  range S := (B.app _).symm.surjective.exists.symm.trans (l.range S)
  aux_sym_6360 X := by
    obtain ⟨A, rfl⟩ := (B.app _).surjective X
    simpa [B.fld_2093] using l.aux_sym_6360 A
  map t X := by
    obtain ⟨A, rfl⟩ := (B.app _).surjective X
    change l.above ((B.app _).symm (Sub.map (t.map (algebraMap ℤ R)) _)) = (l.above ((B.app _).symm _)).map t ⊔ _
    rw [← B.aux_sym_2216, OrderIso.symm_apply_apply, OrderIso.symm_apply_apply]
    exact l.map t A
  comap t X := by
    obtain ⟨A, rfl⟩ := (B.app _).surjective X
    change l.above ((B.app _).symm (Sub.aux_sym_254 (t.map (algebraMap ℤ R)) _)) = (l.above ((B.app _).symm _)).aux_sym_254 t ⊓ _
    rw [← B.matrix_fld_24, OrderIso.symm_apply_apply, OrderIso.symm_apply_apply]
    exact l.comap t A
end Lift

theorem aux_le_lem_4646 : T.aux_sym_9569 1 T.o ≤ T.o := T.aux_sym_2354 1 zero_le_one _ aux_sym_2712
theorem aux_ne_lem_189 : T.rel T.o (T.aux_sym_9569 1 T.o) ≠ ∞ := by
  simpa only [low, aux_eq_lem_16223] using aux_ne_lem_113 (le_refl (T.o.pow Unit))

abbrev aux_sym_21 (T : aux_sym_223) : aux_sym_3844.{0} ℤ := T.toAuxStruct328.aux_sym_273 T.o (T.aux_sym_9569 1 T.o) aux_le_lem_4646 aux_ne_lem_189

def AuxNs334 : (aux_sym_21 T).Sub ι ↪o T.Sub ι :=
  OrderEmbedding.ofMapLEIff (fun X => (AuxNs1697.up ι).symm (AuxStruct328.lift X)) fun _ _ =>
    (AuxNs1697.up ι).symm.le_iff_le.trans AuxStruct328.aux_lem_239

theorem aux_eq_lem_3498 (X : (aux_sym_21 T).Sub ι) : AuxNs1697.up ι (AuxNs334 X) = AuxStruct328.lift X := (AuxNs1697.up ι).apply_symm_apply _
theorem aux_eq_lem_3828 (X Y : (aux_sym_21 T).Sub ι) : AuxNs334 (X ⊓ Y) = AuxNs334 X ⊓ AuxNs334 Y :=
  (congrArg (AuxNs1697.up ι).symm (AuxStruct328.aux_lem_275 X Y)).trans ((AuxNs1697.up ι).symm.map_inf _ _)
theorem aux_eq_lem_7827 (X Y : (aux_sym_21 T).Sub ι) : AuxNs334 (X ⊔ Y) = AuxNs334 X ⊔ AuxNs334 Y :=
  (congrArg (AuxNs1697.up ι).symm (AuxStruct328.aux_eq_lem_137 X Y)).trans ((AuxNs1697.up ι).symm.map_sup _ _)
theorem aux_eq_lem_12819 : AuxNs334 (⊥ : (aux_sym_21 T).Sub ι) = low T ι :=
  (AuxNs1697.up ι).symm_apply_eq.2 <| AuxStruct328.aux_eq_lem_192.trans <| by rw [aux_eq_lem_4301, AuxNs1697.aux_lem_23716]
theorem aux_eq_lem_9540 : AuxNs334 (⊤ : (aux_sym_21 T).Sub ι) = T.o.pow ι :=
  (AuxNs1697.up ι).symm_apply_eq.2 <| AuxStruct328.aux_lem_232.trans <| by rw [AuxNs1697.aux_lem_23716]
theorem eq_of_matrix_lem_156 (t : Matrix κ ι ℤ) (X : (aux_sym_21 T).Sub ι) :
    AuxNs334 (X.map t : (aux_sym_21 T).Sub κ) = (AuxNs334 X).map t ⊔ low T κ :=
  (AuxNs1697.up κ).symm_apply_eq.2 <| (AuxStruct328.aux_lem_116 t X).trans <| by
    rw [OrderIso.map_sup, AuxNs1697.aux_eq_lem_6579, aux_eq_lem_4301, AuxNs1697.aux_lem_23716, aux_eq_lem_3498]
theorem eq_of_matrix_lem_777 (t : Matrix κ ι ℤ) (X : (aux_sym_21 T).Sub κ) :
    AuxNs334 (X.aux_sym_254 t : (aux_sym_21 T).Sub ι) = (AuxNs334 X).aux_sym_254 t ⊓ T.o.pow ι :=
  (AuxNs1697.up ι).symm_apply_eq.2 <| (AuxStruct328.of_matrix_lem_263 t X).trans <| by
    rw [OrderIso.map_inf, AuxNs1697.eq_of_matrix_lem_613, AuxNs1697.aux_lem_23716, aux_eq_lem_3498]
theorem aux_eq_lem_15866 (X Y : (aux_sym_21 T).Sub ι) : T.rel (AuxNs334 X) (AuxNs334 Y) = (aux_sym_21 T).rel X Y := by
  rw [← AuxNs1697.aux_eq_lem_4026 T.toAuxStruct318, aux_eq_lem_3498, aux_eq_lem_3498]
  rfl
theorem aux_lem_19667 {S : T.Sub ι} (h : low T ι ≤ S) (ho : S ≤ T.o.pow ι) : ∃ X : (aux_sym_21 T).Sub ι, AuxNs334 X = S :=
  ⟨AuxStruct328.aux_sym_81 aux_le_lem_4646 aux_ne_lem_189 (AuxNs1697.up ι S), (AuxNs1697.up ι).symm_apply_eq.2 <| (AuxNs1697.aux_eq_lem_2710 aux_le_lem_4646 S).trans <|
    by rw [inf_eq_left.2 ho, ← aux_eq_lem_4301, sup_eq_left.2 h]⟩

private theorem aux_mem_lem_142 {S S' : T.Sub ι} (e : S = S') (h : S' ∈ T.C ι) : S ∈ T.C ι := e ▸ h

theorem aux_lem_3201 : AuxNs1105 (M := (aux_sym_21 T).toAuxStruct26) fun ι _ => {X | AuxNs334 X ∈ T.C ι} where
  bot _ _ := aux_mem_lem_142 aux_eq_lem_12819 aux_mem_lem_1745
  inf {ι} _ X Y hX hY := aux_mem_lem_142 (aux_eq_lem_3828 X Y) ((T.C ι).inf_mem hX hY)
  sup {ι} _ X Y hX hY := aux_mem_lem_142 (aux_eq_lem_7827 X Y) ((T.C ι).sup_mem hX hY)
  map {_ κ} _ _ t X hX := aux_mem_lem_142 (eq_of_matrix_lem_156 t X) ((T.C κ).sup_mem (T.matrix_fld_28 t _ hX) aux_mem_lem_1745)
  comap t X hX :=
    aux_mem_lem_142 ((eq_of_matrix_lem_777 t X).trans (inf_comm _ _)) (T.aux_sym_1331 t _ aux_sym_223.aux_mem_lem_2553 _ hX)

theorem aux_mem_lem_2787 (ι : Type) [Fintype ι] :
    AuxStruct315.aux_decl_224 (L := (aux_sym_21 T).Sub ι) {X | AuxNs334 X ∈ T.C ι} ⊆ {X | AuxNs334 X ∈ T.C ι} := by
  intro X hX
  choose Y hY d using fun n : ℕ => hX (1 / (n + 1)) Nat.one_div_pos_of_nat
  refine T.fld_1412 ι (T.closed (fun n => AuxNs334 (Y n)) _ (fun n => ?_) ?_)
  · have h := T.fld_2495 1 _ (hY n)
    rwa [sup_eq_left.2 (aux_eq_lem_12819.ge.trans (AuxNs334.monotone bot_le))] at h
  · have lim := ENNReal.tendsto_ofReal (squeeze_zero (fun n => AuxStruct315.aux_le_lem_7355 X (Y n)) (fun n => (d n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat)
    rw [ENNReal.ofReal_zero] at lim
    refine lim.congr fun n => ?_
    rw [aux_eq_lem_15866, aux_eq_lem_15866, aux_sym_3844.ennreal_eq_lem_27, aux_sym_3844.ennreal_eq_lem_27, AuxStruct315.aux_eq_lem_10867, AuxStruct315.aux_eq_lem_3486,
      ENNReal.ofReal_add (AuxStruct315.aux_le_lem_9282 ..) (AuxStruct315.aux_le_lem_9282 ..)]

theorem aux_lem_477 (T : aux_sym_223) : Nonempty (Lift T ℤ) := by
  refine ⟨aux_sym_3844.aux_decl_157 _ (aux_sym_3844.aux_lem_4779 aux_lem_3201 aux_mem_lem_2787), fun {ι} _ => OrderEmbedding.ofMapLEIff
    (fun X => AuxNs334 (aux_lem_3201.aux_sym_362.app ι X)) fun _ _ => AuxNs334.le_iff_le, fun {ι} _ S => ⟨?_, fun ⟨hS, h, ho⟩ => ?_⟩,
    fun X => ?_, fun t X => eq_of_matrix_lem_156 t (aux_lem_3201.aux_sym_362.app _ X), fun t X => eq_of_matrix_lem_777 t (aux_lem_3201.aux_sym_362.app _ X)⟩
  · rintro ⟨X, rfl⟩
    exact ⟨aux_lem_3201.aux_eq_lem_222.le ⟨X, rfl⟩, aux_eq_lem_12819.ge.trans (AuxNs334.monotone bot_le),
      (AuxNs334.monotone le_top).trans aux_eq_lem_9540.le⟩
  · obtain ⟨X, rfl⟩ := aux_lem_19667 h ho
    obtain ⟨Y, rfl⟩ := aux_lem_3201.aux_eq_lem_222.ge (show X ∈ {X | AuxNs334 X ∈ T.C ι} from hS)
    exact ⟨Y, rfl⟩
  · rw [aux_sym_223.aux_sym_332, ← low, ← aux_eq_lem_12819]
    exact congrArg ENNReal.toReal (aux_eq_lem_15866 _ _).symm

theorem Lift.matrix_lem_119 (l : Lift T ℤ) (q : ℤ) : l.above (Sub.map (Matrix.of fun _ _ : Unit => q) ⊤) =
    (T.o.pow Unit).map (q • (1 : Matrix Unit Unit ℤ)) ⊔ low T Unit := by
  have e : (Matrix.of fun _ _ : Unit => q) = q • (1 : Matrix Unit Unit ℤ) := by ext; simp
  rw [e, ← l.aux_eq_lem_7394]
  exact l.map _ ⊤

theorem aux_nonempty_lem_5 (h : T.matrixDef_262) : Nonempty (Lift T ℚ) := by
  obtain ⟨l⟩ := aux_lem_477 T
  obtain ⟨N, ⟨B⟩⟩ := aux_sym_3844.exists_of_matrix_lem_9 l.M fun q hq => by
    have aux_sym_1139 : Sub.map (Matrix.of fun _ _ : Unit => q) (⊤ : l.M.Sub Unit) = ⊤ := l.above.injective <| by
      rw [l.matrix_lem_119, h _ aux_sym_223.aux_mem_lem_2553 q hq, l.aux_eq_lem_7394, sup_eq_left.2 aux_sym_7602]
    have e := aux_sym_3844.eq_of_matrix_lem_354 (Matrix.of fun _ _ : Unit => q) (⊤ : l.M.Sub Unit)
    rw [aux_sym_1139, top_inf_eq, left_eq_add] at e
    exact (aux_sym_3844.aux_eq_lem_8229 bot_le (e.trans aux_sym_3844.aux_eq_zero_lem_1398.symm).le).symm
  exact ⟨l.aux_sym_4025 B⟩

theorem zmod_nonempty_of_prime_lem (P : ℕ) [hP : Fact P.Prime] (h : T.AuxNs4 P) : Nonempty (Lift T (ZMod P)) := by
  obtain ⟨l⟩ := aux_lem_477 T
  obtain ⟨N, ⟨B⟩⟩ := aux_sym_3844.zmod_exists_of_matrix_lem l.M P <| l.above.injective <| by
    rw [l.matrix_lem_119, h _ aux_sym_223.aux_mem_lem_2553 P (Int.natCast_ne_zero.2 hP.out.ne_zero), padicValInt_self, Nat.cast_one,
      l.aux_eq_lem_9106, sup_idem]
  exact ⟨l.aux_sym_4025 B⟩
end MatrixAlgHomNs2

end aux_sym_4249

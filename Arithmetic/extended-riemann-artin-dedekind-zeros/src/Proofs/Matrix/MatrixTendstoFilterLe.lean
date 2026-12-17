module
public import Proofs.Matrix.MatrixTendstoNhds9

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs1472
open AuxStruct26 AuxStruct26.Sub
variable {N : AuxStruct262.{0} ℤ} {ι κ : Type} [Fintype ι] [Fintype κ]

private theorem aux_le_lem_6169 {M : AuxStruct318.{0} ℤ} (X Y Z : M.toAuxStruct26.Sub ι) : M.rel X (Y ⊔ Z) ≤ M.rel X Y := by
  simpa [M.aux_sym_7315 (le_sup_left : Y ≤ Y ⊔ Z)] using M.aux_le_lem_7259 X Y (Y ⊔ Z)

variable (N ι) in
structure AuxNs3738 where
  a : ℕ → N.L ι
  anti : Antitone a
  ge : ∀ q : ℕ, auxDef_9026 N q ι ≤ a q

namespace AuxNs3738
variable (A B : AuxNs3738 N ι) (C : AuxNs3738 N κ)

theorem aux_lem_29256 : AuxNs3756 (aux_sym_363 N) fun q => (A.a q).1 :=
  ⟨fun _ _ h => A.anti h, fun q => (aux_eq_lem_15647 q).le.trans (A.ge q)⟩

def auxDef_11354 (a : ℕ → N.L ι) (h : Antitone a) : AuxNs3738 N ι where
  a q := a q ⊔ auxDef_9026 N q ι
  anti _ _ hq := sup_le_sup (h hq) (aux_lem_5018 (Nat.cast_le.2 hq))
  ge _ := le_sup_right

def aux_decl_417 : AuxNs3738 N ι := ⟨fun q => auxDef_9026 N q ι, fun _ _ hq => aux_lem_5018 (Nat.cast_le.2 hq), fun _ => le_rfl⟩

def auxDef_7587 (D : N.L ι) : AuxNs3738 N ι :=
  ⟨fun q => A.a q ⊔ D, fun _ _ hq => sup_le_sup_right (A.anti hq) D, fun q => (A.ge q).trans le_sup_left⟩

def auxDef_4305 {s : ℕ → N.toAuxStruct26.Sub ι} (hs : AuxNs3756 (aux_sym_363 N) s) (mem : ∀ q, s q ∈ N.L ι) : AuxNs3738 N ι :=
  ⟨fun q => ⟨s q, mem q⟩, hs.anti, fun q => Subtype.coe_le_coe.1 ((aux_eq_lem_15647 q).ge.trans (hs.ge q))⟩

theorem of_matrix_lem_27 (t : Matrix κ ι ℤ) : AuxNs3756 (aux_sym_363 N) fun q => (A.a q).1.map t ⊔ (C.a q).1 :=
  ⟨fun _ _ h => sup_le_sup (aux_lem_91 t (A.aux_lem_29256.anti h)) (C.aux_lem_29256.anti h), fun q => le_sup_of_le_right (C.aux_lem_29256.ge q)⟩

def matrixDef_57 (t : Matrix κ ι ℤ) : AuxNs3738 N κ :=
  auxDef_4305 (A.of_matrix_lem_27 C t) fun q => N.matrix_fld_12 t _ (A.a q).2 _ (C.a q).2

def aux_sym_7234 (t : Matrix κ ι ℤ) : AuxNs3738 N ι :=
  auxDef_4305 (A.aux_lem_29256.aux_decl_208 (C.aux_lem_29256.aux_sym_254 t)) fun q => N.aux_sym_10104 t _ (A.a q).2 _ (C.a q).2

variable (r : aux_sym_96 N.toAuxStruct318 (aux_sym_363 N))

def aux_decl_25 : r.N.toAuxStruct26.Sub ι := r.lim fun q => (A.a q).1

theorem aux_eq_lem_4511 (a : ℕ → N.L ι) (h : Antitone a) : (auxDef_11354 a h).aux_decl_25 r = r.lim fun q => (a q).1 := by
  have e := aux_sym_96.aux_eq_lem_15290 aux_lem_1233 r (A := fun q => (a q).1) fun _ _ hq => h hq
  simp only [aux_eq_lem_15647] at e
  exact e

theorem aux_eq_lem_12167 : (aux_decl_417 : AuxNs3738 N ι).aux_decl_25 r = ⊥ := by
  have e := aux_sym_96.aux_eq_lem_15290 aux_lem_1233 r (A := fun _ => (⊥ : N.toAuxStruct26.Sub ι)) antitone_const
  simp only [bot_sup_eq, aux_eq_lem_15647, r.bot] at e
  exact e

theorem aux_eq_lem_5847 (D : N.L ι) : (A.auxDef_7587 D).aux_decl_25 r = A.aux_decl_25 r ⊔ aux_sym_240 r D.1 :=
  r.sup A.aux_lem_29256.anti antitone_const

theorem eq_of_matrix_lem_190 (t : Matrix κ ι ℤ) : (A.matrixDef_57 C t).aux_decl_25 r = (A.aux_decl_25 r).map t ⊔ C.aux_decl_25 r :=
  (r.sup (fun _ _ h => aux_lem_91 t (A.aux_lem_29256.anti h)) C.aux_lem_29256.anti).trans
    (congrArg (· ⊔ C.aux_decl_25 r) (r.map t A.aux_lem_29256.anti))

theorem eq_of_matrix_lem_701 (t : Matrix κ ι ℤ) : (A.aux_sym_7234 C t).aux_decl_25 r = A.aux_decl_25 r ⊓ (C.aux_decl_25 r).aux_sym_254 t :=
  (r.inf A.aux_lem_29256 (C.aux_lem_29256.aux_sym_254 t)).trans (congrArg (A.aux_decl_25 r ⊓ ·) (r.comap t C.aux_lem_29256))

theorem aux_lem_21979 (s : ℝ) : Antitone fun q => N.shift s ι (A.a q) := (N.shift s ι).monotone.comp_antitone A.anti

def auxDef_12434 (s : ℝ) : r.N.toAuxStruct26.Sub ι := r.lim fun q => (N.shift s ι (A.a q)).1

variable {A B} in
theorem aux_le_lem_6118 (s : ℝ) (h : A.aux_decl_25 r ≤ B.aux_decl_25 r) : A.auxDef_12434 r s ≤ B.auxDef_12434 r s := by
  refine r.of_tendsto_nhds_lem (A.aux_lem_21979 s) (B.aux_lem_21979 s) fun q => ?_
  have t := r.tendsto_nhds_lem_81 A.aux_lem_29256.anti B.aux_lem_29256.anti h q
  rw [B.aux_lem_29256.aux_eq_lem_15290 q] at t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t (fun _ => bot_le) fun _ => ?_
  exact (aux_le_lem_6169 _ _ _).trans (N.fld_217 s ι _ _).le

theorem aux_lem_6461 (D : N.L ι) : ∃ b ∈ N.L ι, aux_sym_240 r b = A.aux_decl_25 r ⊔ aux_sym_240 r D.1 := by
  have anti := (A.auxDef_7587 D).aux_lem_29256.anti
  obtain ⟨b, hb, le, lim⟩ :=
    aux_sym_1234 (fun n => ((A.auxDef_7587 D).a n).2) anti D fun _ => Subtype.coe_le_coe.2 le_sup_right
  refine ⟨b, hb, (le_antisymm (r.mono antitone_const anti le)
    (r.of_tendsto_nhds_lem anti antitone_const fun q => ?_)).trans (A.aux_eq_lem_5847 r D)⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim (fun _ => bot_le)
    fun _ => aux_le_lem_6169 _ _ _

theorem i_sup_eq_lem_41 : r.N.rel (A.aux_decl_25 r) (B.aux_decl_25 r) = ⨆ φ : ℕ, r.N.rel (A.aux_decl_25 r) (B.aux_decl_25 r ⊔ aux_sym_240 r (N.auxDef_3261 φ ι)) := by
  refine le_antisymm ((r.rel A.aux_lem_29256.anti B.aux_lem_29256.anti).trans_le (iSup_le fun q => le_iSup_of_le q ?_))
    (iSup_le fun _ => aux_le_lem_6169 _ _ _)
  have hB : Antitone fun q' => (B.a q').1 ⊔ N.auxDef_3261 q ι := fun _ _ h => sup_le_sup_right (B.aux_lem_29256.anti h) _
  have e : B.aux_decl_25 r ⊔ aux_sym_240 r (N.auxDef_3261 q ι) = r.lim fun q' => (B.a q').1 ⊔ N.auxDef_3261 q ι :=
    (r.sup B.aux_lem_29256.anti antitone_const).symm
  rw [e]
  refine le_of_le_of_eq (le_iSup_of_le q (le_of_eq ?_)) (r.rel A.aux_lem_29256.anti hB).symm
  beta_reduce
  rw [aux_eq_lem_15647, sup_assoc, sup_idem]
end AuxNs3738

variable (r : aux_sym_96 N.toAuxStruct318 (aux_sym_363 N))

theorem aux_lem_61 : SupClosed (Set.range fun A : AuxNs3738 N ι => A.aux_decl_25 r) := by
  rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
  exact ⟨AuxNs3738.auxDef_11354 (fun q => A.a q ⊔ B.a q) fun _ _ h => sup_le_sup (A.anti h) (B.anti h),
    (AuxNs3738.aux_eq_lem_4511 r _ _).trans (r.sup A.aux_lem_29256.anti B.aux_lem_29256.anti)⟩

theorem aux_lem_97 : InfClosed (Set.range fun A : AuxNs3738 N ι => A.aux_decl_25 r) := by
  rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
  exact ⟨⟨fun q => A.a q ⊓ B.a q, fun _ _ h => inf_le_inf (A.anti h) (B.anti h), fun q => le_inf (A.ge q) (B.ge q)⟩,
    r.inf A.aux_lem_29256 B.aux_lem_29256⟩

def imC (ι : Type) [Fintype ι] : Sublattice (r.N.toAuxStruct26.Sub ι) :=
  ⟨Set.range fun A : AuxNs3738 N ι => A.aux_decl_25 r, aux_lem_61 r, aux_lem_97 r⟩

private theorem aux_mem_lem_417 (D : N.L ι) : aux_sym_240 r D.1 ∈ imC r ι :=
  ⟨_, AuxNs3738.aux_eq_lem_4511 r (fun _ => D) antitone_const⟩

theorem mem_of_matrix_lem_26 (t : Matrix κ ι ℤ) {S : r.N.toAuxStruct26.Sub ι} (hS : S ∈ imC r ι) : S.map t ∈ imC r κ := by
  obtain ⟨A, rfl⟩ := hS
  exact ⟨A.matrixDef_57 AuxNs3738.aux_decl_417 t, (A.eq_of_matrix_lem_190 _ r t).trans (by rw [AuxNs3738.aux_eq_lem_12167, sup_bot_eq])⟩

open Classical in
def aux_sym_9569 (t : ℝ) (S : r.N.toAuxStruct26.Sub ι) : r.N.toAuxStruct26.Sub ι :=
  if h : ∃ A : AuxNs3738 N ι, A.aux_decl_25 r = S then h.choose.auxDef_12434 r (-t) else S

theorem aux_eq_lem_2162 (t : ℝ) (A : AuxNs3738 N ι) : aux_sym_9569 r t (A.aux_decl_25 r) = A.auxDef_12434 r (-t) := by
  have h : ∃ B : AuxNs3738 N ι, B.aux_decl_25 r = A.aux_decl_25 r := ⟨A, rfl⟩
  simp only [aux_sym_9569, h, ↓reduceDIte]
  exact le_antisymm (AuxNs3738.aux_le_lem_6118 r _ h.choose_spec.le) (AuxNs3738.aux_le_lem_6118 r _ h.choose_spec.ge)

private theorem aux_eq_lem_1781 (c : ℝ) : r.lim (fun q : ℕ => N.auxDef_3261 (q - c) ι) = ⊥ := by
  refine le_bot_iff.1 ((r.aux_le_lem_29 (fun _ _ h => aux_lem_5018 (sub_le_sub_right (Nat.cast_le.2 h) c))
    antitone_const fun q => ⟨q + ⌈c⌉₊, ?_⟩).trans_eq (r.bot ι))
  rw [bot_sup_eq, aux_eq_lem_15647]
  exact aux_lem_5018 (show (q : ℝ) ≤ ((q + ⌈c⌉₊ : ℕ) : ℝ) - c by push_cast; linarith [Nat.le_ceil c])

theorem aux_eq_lem_9276 (t : ℝ) (A : N.L ι) : aux_sym_9569 r t (aux_sym_240 r A.1) = aux_sym_240 r (N.shift (-t) ι A).1 := by
  have e : aux_sym_240 r A.1 = (AuxNs3738.auxDef_11354 (fun _ => A) antitone_const).aux_decl_25 r := (AuxNs3738.aux_eq_lem_4511 r _ _).symm
  rw [e, aux_eq_lem_2162]
  refine (congrArg r.lim (funext fun q => aux_eq_lem_4706 (-t) q A)).trans
    ((r.sup antitone_const fun _ _ h => aux_lem_5018 (sub_le_sub_right (Nat.cast_le.2 h) _)).trans ?_)
  rw [aux_eq_lem_1781, sup_bot_eq]
  rfl

theorem aux_eq_lem_2090 (φ : ℝ) : aux_sym_9569 r φ ((aux_sym_240 r N.o).pow ι) = aux_sym_240 r (N.auxDef_3261 φ ι) := by
  rw [← aux_eq_lem_3195]
  exact aux_eq_lem_9276 r φ ⟨_, N.aux_sym_2712 ι⟩

theorem aux_sym_8679 (t φ : ℝ) (A : AuxNs3738 N ι) :
    aux_sym_9569 r t (A.aux_decl_25 r) ⊔ aux_sym_240 r (N.auxDef_3261 φ ι) = aux_sym_9569 r t (A.aux_decl_25 r ⊔ aux_sym_240 r (N.auxDef_3261 (φ - t) ι)) := by
  have e := A.aux_eq_lem_5847 r (auxDef_9026 N (φ - t) ι)
  rw [aux_eq_lem_9778] at e
  rw [← e, aux_eq_lem_2162, aux_eq_lem_2162]
  refine (r.sup (A.aux_lem_21979 (-t)) antitone_const).symm.trans (congrArg r.lim (funext fun q => ?_))
  refine Eq.trans ?_ (aux_eq_lem_4706 (-t) (φ - t) (A.a q)).symm
  rw [sub_neg_eq_add, sub_add_cancel]

variable (h : N.AuxNs5212)
include h

theorem aux_lem_376 (S : ℕ → r.N.toAuxStruct26.Sub ι) (hS : ∀ n, S n ∈ auxDef_13428 r h ι)
    (step : ∀ n, S n = S (n + 1) ⊔ aux_sym_240 r (N.auxDef_3261 n ι)) : ∃ T ∈ imC r ι, ∀ n : ℕ, T ⊔ aux_sym_240 r (N.auxDef_3261 n ι) = S n := by
  choose D hD e using hS
  have key : ∀ n, D n = D (n + 1) ⊔ N.auxDef_3261 n ι := fun n => by
    have m := (N.L ι).sup_mem (hD (n + 1)) (aux_mem_lem_1920 (n : ℝ))
    have e' : aux_sym_240 r (D n) = aux_sym_240 r (D (n + 1) ⊔ N.auxDef_3261 n ι) := by rw [aux_eq_lem_15826, e, e]; exact step n
    exact le_antisymm ((aux_iff_lem_1470 r (aux_lem_13594 h m)).1 e'.le) ((aux_iff_lem_1470 r (aux_lem_13594 h (hD n))).1 e'.ge)
  have ge : ∀ n : ℕ, N.auxDef_3261 n ι ≤ D n := fun n => by rw [key n]; exact le_sup_right
  have anti : Antitone D := antitone_nat_of_succ_le fun n => by rw [key n]; exact le_sup_left
  refine ⟨(AuxNs3738.auxDef_4305 (s := D) ⟨anti, fun q => (aux_eq_lem_15647 q).trans_le (ge q)⟩ hD).aux_decl_25 r, ⟨_, rfl⟩, fun n => ?_⟩
  have tail : ∀ q, n ≤ q → D q ⊔ N.auxDef_3261 n ι = D n := fun q hq => by
    induction q, hq using Nat.le_induction with
    | base => exact sup_eq_left.2 (ge n)
    | succ q hq ih =>
      rw [← ih, key q, sup_assoc, sup_eq_right.2 (aux_lem_5018 (Nat.cast_le.2 hq) : N.auxDef_3261 q ι ≤ N.auxDef_3261 n ι)]
  rw [← e n]
  exact (r.sup anti antitone_const).symm.trans
    (r.aux_eq_lem_5364 (fun _ _ hab => sup_le_sup_right (anti hab) _) antitone_const n tail)

def aux_decl_184 : aux_sym_223 where
  toAuxStruct262 := norm r h
  C ι _ := imC r ι
  fld_1412 ι _ := by
    rintro _ ⟨D, hD, rfl⟩
    exact aux_mem_lem_417 r ⟨D, hD⟩
  bot_mem' ι _ := ⟨AuxNs3738.aux_decl_417, AuxNs3738.aux_eq_lem_12167 r⟩
  matrix_fld_28 t _ := mem_of_matrix_lem_26 r t
  aux_sym_1331 t := by
    rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
    exact ⟨A.aux_sym_7234 B t, A.eq_of_matrix_lem_701 B r t⟩
  fld_1739 S hS T hT := by
    classical
    rw [matrix_eq_lem_157]
    exact (imC r _).sup_mem (mem_of_matrix_lem_26 r _ hS) (mem_of_matrix_lem_26 r _ hT)
  aux_sym_9569 t _ _ := aux_sym_9569 r t
  aux_sym_7336 t ι _ := by
    rintro _ ⟨A, rfl⟩
    show aux_sym_9569 r t (A.aux_decl_25 r) ∈ imC r ι
    rw [aux_eq_lem_2162]
    exact ⟨_, AuxNs3738.aux_eq_lem_4511 r _ (A.aux_lem_21979 (-t))⟩
  fld_178 t ι _ S := by
    obtain ⟨D, rfl⟩ := (auxDef_3347 r h ι).surjective S
    show aux_sym_9569 r t (auxDef_3347 r h ι D).1 = (auxDef_3332 r h (-t) ι (auxDef_3347 r h ι D)).1
    rw [aux_lem_13061, aux_eq_lem_6156, aux_eq_lem_6156]
    exact aux_eq_lem_9276 r t D
  aux_sym_2354 t ht ι _ := by
    rintro _ ⟨A, rfl⟩
    show aux_sym_9569 r t (A.aux_decl_25 r) ≤ A.aux_decl_25 r
    rw [aux_eq_lem_2162]
    exact r.mono (A.aux_lem_21979 _) A.aux_lem_29256.anti fun q =>
      (h.chain t ht ι _).trans_eq (by rw [← N.shift_add, add_neg_cancel, aux_lem_18303])
  aux_sym_8679 t φ ι _ := by
    rintro _ ⟨A, rfl⟩
    dsimp only [norm]
    rw [aux_eq_lem_2090, aux_eq_lem_2090]
    exact aux_sym_8679 r t φ A
  fld_2495 φ ι _ := by
    rintro _ ⟨A, rfl⟩
    obtain ⟨b, hb, e⟩ := A.aux_lem_6461 r (auxDef_9026 N φ ι)
    exact ⟨b, hb, e.trans (congrArg _ (aux_eq_lem_2090 r φ).symm)⟩
  aux_sym_3789 := by
    rintro ι _ _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
    show r.N.rel (A.aux_decl_25 r) (B.aux_decl_25 r) = ⨆ φ : ℕ, r.N.rel (A.aux_decl_25 r ⊔ B.aux_decl_25 r ⊔ aux_sym_9569 r φ ((aux_sym_240 r N.o).pow ι))
      (B.aux_decl_25 r ⊔ aux_sym_9569 r φ ((aux_sym_240 r N.o).pow ι))
    refine (A.i_sup_eq_lem_41 B r).trans (iSup_congr fun φ => ?_)
    rw [aux_eq_lem_2090, sup_assoc, AuxStruct318.aux_eq_lem_15046]
  limit S hS step := by
    dsimp only [norm] at hS step ⊢
    simp only [aux_eq_lem_2090] at step ⊢
    exact aux_lem_376 r h S hS step
  tails := by
    rintro ι _ _ ⟨D, hD, rfl⟩
    dsimp only [norm]
    refine Tendsto.congr (fun φ => ?_) (h.tails D hD)
    rw [aux_eq_lem_2090, aux_eq_lem_2090, aux_eq_lem_16262 r _ (aux_lem_13594 h (aux_mem_lem_1920 _)), aux_eq_lem_16262 r _ (aux_lem_13594 h hD)]

end aux_sym_4249.AuxNs1472

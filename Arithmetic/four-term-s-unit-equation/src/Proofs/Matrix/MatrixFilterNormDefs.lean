module

public import Proofs.Matrix.MatrixTendstoNhds5

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs1472
open AuxStruct26 AuxStruct26.Sub
variable {N : AuxStruct262.{0} ℤ} {ι κ : Type} [Fintype ι] [Fintype κ]

variable (N ι) in
structure AuxNs3738 where
  a : ℕ → N.L ι
  anti : Antitone a
  ge : ∀ q : ℕ, auxDef_9026 N q ι ≤ a q

namespace AuxNs3738
variable (A B : AuxNs3738 N ι) (C : AuxNs3738 N κ)

theorem aux_lem_29256 : AuxNs3756 (aux_sym_363 N) fun q => (A.a q).1 := ⟨A.anti, fun q => (aux_eq_lem_15647 q).trans_le (A.ge q)⟩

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
  ⟨fun _ _ hq => sup_le_sup (aux_lem_91 t (A.aux_lem_29256.anti hq)) (C.aux_lem_29256.anti hq),
    fun q => (C.aux_lem_29256.ge q).trans le_sup_right⟩

def matrixDef_57 (t : Matrix κ ι ℤ) : AuxNs3738 N κ :=
  auxDef_4305 (A.of_matrix_lem_27 C t) fun q => N.matrix_fld_12 t _ (A.a q).2 _ (C.a q).2

def aux_sym_7234 (t : Matrix κ ι ℤ) : AuxNs3738 N ι :=
  auxDef_4305 (A.aux_lem_29256.aux_decl_208 (C.aux_lem_29256.aux_sym_254 t)) fun q => N.aux_sym_10104 t _ (A.a q).2 _ (C.a q).2

variable (r : aux_sym_96 N.toAuxStruct318 (aux_sym_363 N))

def aux_decl_25 : r.N.toAuxStruct26.Sub ι := r.lim fun q => (A.a q).1

theorem aux_eq_lem_4511 (a : ℕ → N.L ι) (h : Antitone a) : (auxDef_11354 a h).aux_decl_25 r = r.lim fun q => (a q).1 := by
  rw [← r.aux_eq_lem_15290 aux_lem_1233 (A := fun q => (a q).1) h]
  simp only [aux_eq_lem_15647]
  rfl

theorem aux_eq_lem_12167 : (aux_decl_417 : AuxNs3738 N ι).aux_decl_25 r = ⊥ := by
  rw [← r.bot, ← r.aux_eq_lem_15290 aux_lem_1233 antitone_const]
  simp only [aux_eq_lem_15647, bot_sup_eq]
  rfl

theorem aux_eq_lem_5847 (D : N.L ι) : (A.auxDef_7587 D).aux_decl_25 r = A.aux_decl_25 r ⊔ aux_sym_240 r D.1 := r.sup A.aux_lem_29256.anti antitone_const

theorem eq_of_matrix_lem_190 (t : Matrix κ ι ℤ) : (A.matrixDef_57 C t).aux_decl_25 r = (A.aux_decl_25 r).map t ⊔ C.aux_decl_25 r := by
  rw [aux_decl_25, aux_decl_25, aux_decl_25, ← r.map t A.aux_lem_29256.anti]
  exact r.sup (fun _ _ hq => aux_lem_91 t (A.aux_lem_29256.anti hq)) C.aux_lem_29256.anti

theorem eq_of_matrix_lem_701 (t : Matrix κ ι ℤ) : (A.aux_sym_7234 C t).aux_decl_25 r = A.aux_decl_25 r ⊓ (C.aux_decl_25 r).aux_sym_254 t := by
  rw [aux_decl_25, aux_decl_25, aux_decl_25, ← r.comap t C.aux_lem_29256]
  exact r.inf A.aux_lem_29256 (C.aux_lem_29256.aux_sym_254 t)

theorem aux_lem_21979 (s : ℝ) : Antitone fun q => N.shift s ι (A.a q) := fun _ _ hq => (N.shift s ι).monotone (A.anti hq)

def auxDef_12434 (s : ℝ) : r.N.toAuxStruct26.Sub ι := r.lim fun q => (N.shift s ι (A.a q)).1

variable {A B} in
theorem aux_le_lem_6118 (s : ℝ) (h : A.aux_decl_25 r ≤ B.aux_decl_25 r) : A.auxDef_12434 r s ≤ B.auxDef_12434 r s := by
  refine r.of_tendsto_nhds_lem (A.aux_lem_21979 s) (B.aux_lem_21979 s) fun q => ?_
  refine AuxStruct318.aux_sym_7087.of_tendsto_eventually_lem_3 (r.tendsto_nhds_lem_81 A.aux_lem_29256.anti B.aux_lem_29256.anti h q) (.of_forall fun q' => ?_)
  rw [B.aux_lem_29256.aux_eq_lem_15290, ← N.fld_217 s]
  exact N.aux_le_lem_9646 _ le_sup_left

theorem aux_lem_6461 (D : N.L ι) : ∃ b ∈ N.L ι, aux_sym_240 r b = A.aux_decl_25 r ⊔ aux_sym_240 r D.1 := by
  obtain ⟨b, hb, le, lim⟩ := aux_sym_1234 (fun q => ((A.auxDef_7587 D).a q).2) (A.auxDef_7587 D).aux_lem_29256.anti D fun _ => le_sup_right
  refine ⟨b, hb, ?_⟩
  rw [← aux_eq_lem_5847]
  exact le_antisymm (r.mono antitone_const (A.auxDef_7587 D).aux_lem_29256.anti le)
    (r.of_tendsto_nhds_lem (A.auxDef_7587 D).aux_lem_29256.anti antitone_const fun q =>
      AuxStruct318.aux_sym_7087.of_tendsto_eventually_lem_3 lim (.of_forall fun _ => N.aux_le_lem_9646 _ le_sup_left))

theorem i_sup_eq_lem_41 : r.N.rel (A.aux_decl_25 r) (B.aux_decl_25 r) = ⨆ φ : ℕ, r.N.rel (A.aux_decl_25 r) (B.aux_decl_25 r ⊔ aux_sym_240 r (N.auxDef_3261 φ ι)) := by
  refine le_antisymm ?_ (iSup_le fun φ => r.N.aux_le_lem_9646 _ le_sup_left)
  rw [aux_decl_25, aux_decl_25, r.rel A.aux_lem_29256.anti B.aux_lem_29256.anti]
  refine iSup_mono fun q => ?_
  rw [aux_sym_240, ← r.sup B.aux_lem_29256.anti antitone_const,
    r.rel A.aux_lem_29256.anti fun _ _ h => sup_le_sup_right (B.aux_lem_29256.anti h) _]
  refine le_iSup_of_le q (iInf_mono fun q' => N.aux_le_lem_9646 _ ?_)
  simp only [aux_eq_lem_15647, sup_assoc, sup_idem, le_refl]
end AuxNs3738

variable (r : aux_sym_96 N.toAuxStruct318 (aux_sym_363 N))

theorem aux_lem_61 : SupClosed (Set.range fun A : AuxNs3738 N ι => A.aux_decl_25 r) := by
  classical
  rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
  exact ⟨A.matrixDef_57 B 1, by simp only [AuxNs3738.eq_of_matrix_lem_190, Sub.aux_lem_78]⟩

theorem aux_lem_97 : InfClosed (Set.range fun A : AuxNs3738 N ι => A.aux_decl_25 r) := by
  classical
  rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
  exact ⟨A.aux_sym_7234 B 1, by simp only [AuxNs3738.eq_of_matrix_lem_701, aux_lem_27450]⟩

def imC (ι : Type) [Fintype ι] : Sublattice (r.N.toAuxStruct26.Sub ι) :=
  ⟨Set.range fun A : AuxNs3738 N ι => A.aux_decl_25 r, aux_lem_61 r, aux_lem_97 r⟩

theorem mem_of_matrix_lem_26 (t : Matrix κ ι ℤ) {S : r.N.toAuxStruct26.Sub ι} (hS : S ∈ imC r ι) : S.map t ∈ imC r κ := by
  obtain ⟨A, rfl⟩ := hS
  exact ⟨A.matrixDef_57 .aux_decl_417 t, by simp only [AuxNs3738.eq_of_matrix_lem_190, AuxNs3738.aux_eq_lem_12167, sup_bot_eq]⟩

open Classical in
def aux_sym_9569 (t : ℝ) (S : r.N.toAuxStruct26.Sub ι) : r.N.toAuxStruct26.Sub ι :=
  if h : ∃ A : AuxNs3738 N ι, A.aux_decl_25 r = S then h.choose.auxDef_12434 r (-t) else S

theorem aux_eq_lem_2162 (t : ℝ) (A : AuxNs3738 N ι) : aux_sym_9569 r t (A.aux_decl_25 r) = A.auxDef_12434 r (-t) := by
  have h : ∃ B : AuxNs3738 N ι, B.aux_decl_25 r = A.aux_decl_25 r := ⟨A, rfl⟩
  rw [aux_sym_9569, dite_eq_left h]
  exact le_antisymm (AuxNs3738.aux_le_lem_6118 r _ h.choose_spec.le) (AuxNs3738.aux_le_lem_6118 r _ h.choose_spec.ge)

theorem aux_eq_lem_9276 (t : ℝ) (A : N.L ι) : aux_sym_9569 r t (aux_sym_240 r A.1) = aux_sym_240 r (N.shift (-t) ι A).1 := by
  let B : AuxNs3738 N ι := .auxDef_11354 (fun _ => A) antitone_const
  rw [show aux_sym_240 r A.1 = B.aux_decl_25 r from (AuxNs3738.aux_eq_lem_4511 r _ _).symm, aux_eq_lem_2162]
  have e : ∀ q : ℕ, (N.shift (-t) ι (B.a q)).1 = (N.shift (-t) ι A).1 ⊔ N.auxDef_3261 (q - -t) ι :=
    fun q => aux_eq_lem_4706 _ _ A
  refine le_antisymm (r.aux_le_lem_29 (B.aux_lem_21979 _) antitone_const fun q => ⟨q + ⌈-t⌉₊, ?_⟩)
    (r.mono antitone_const (B.aux_lem_21979 _) fun q => le_sup_left.trans (e q).ge)
  rw [e, aux_eq_lem_15647]
  refine sup_le_sup_left (aux_lem_5018 ?_) _
  push_cast
  linarith [Nat.le_ceil (-t)]

theorem aux_eq_lem_2090 (φ : ℝ) : aux_sym_9569 r φ ((aux_sym_240 r N.o).pow ι) = aux_sym_240 r (N.auxDef_3261 φ ι) := by
  rw [← aux_eq_lem_3195]
  exact aux_eq_lem_9276 r φ ⟨_, N.aux_sym_2712 ι⟩

theorem aux_sym_8679 (t φ : ℝ) (A : AuxNs3738 N ι) :
    aux_sym_9569 r t (A.aux_decl_25 r) ⊔ aux_sym_240 r (N.auxDef_3261 φ ι) = aux_sym_9569 r t (A.aux_decl_25 r ⊔ aux_sym_240 r (N.auxDef_3261 (φ - t) ι)) := by
  rw [← aux_eq_lem_9778 (φ - t), ← AuxNs3738.aux_eq_lem_5847, aux_eq_lem_2162, aux_eq_lem_2162, AuxNs3738.auxDef_12434, AuxNs3738.auxDef_12434, aux_sym_240,
    ← r.sup (A := fun q => (N.shift (-t) ι (A.a q)).1) (A.aux_lem_21979 _) antitone_const]
  refine congrArg _ (funext fun q => ?_)
  rw [show (A.auxDef_7587 (auxDef_9026 N (φ - t) ι)).a q = A.a q ⊔ auxDef_9026 N (φ - t) ι from rfl, aux_eq_lem_4706,
    show φ - t - -t = φ by ring]

variable (h : N.AuxNs5212)
include h

theorem aux_lem_376 (S : ℕ → r.N.toAuxStruct26.Sub ι) (hS : ∀ n, S n ∈ auxDef_13428 r h ι)
    (step : ∀ n, S n = S (n + 1) ⊔ aux_sym_240 r (N.auxDef_3261 n ι)) : ∃ T ∈ imC r ι, ∀ n : ℕ, T ⊔ aux_sym_240 r (N.auxDef_3261 n ι) = S n := by
  choose a ha e using hS
  have aux_sym_10834 : ∀ n, a n = a (n + 1) ⊔ N.auxDef_3261 n ι := fun n => by
    have e' : aux_sym_240 r (a n) = aux_sym_240 r (a (n + 1) ⊔ N.auxDef_3261 n ι) := by rw [aux_eq_lem_15826, e, e, ← step]
    exact le_antisymm
      ((aux_iff_lem_1470 r (aux_lem_13594 h ((N.L ι).supClosed (ha _) (aux_mem_lem_1920 _)))).1 e'.le)
      ((aux_iff_lem_1470 r (aux_lem_13594 h (ha n))).1 e'.ge)
  have tow : AuxNs3756 (aux_sym_363 N) a := ⟨antitone_nat_of_succ_le fun q => le_sup_left.trans (aux_sym_10834 q).ge,
    fun q => (aux_eq_lem_15647 q).le.trans (le_sup_right.trans (aux_sym_10834 q).ge)⟩
  let A : AuxNs3738 N ι := .auxDef_4305 tow ha
  refine ⟨_, ⟨A, rfl⟩, fun n => ?_⟩
  rw [← aux_eq_lem_9778, ← AuxNs3738.aux_eq_lem_5847, ← e]
  refine r.aux_eq_lem_5364 (A.auxDef_7587 _).aux_lem_29256.anti antitone_const n fun q hq => ?_
  change a q ⊔ N.auxDef_3261 n ι = a n
  induction q, hq using Nat.le_induction with
  | base => exact sup_eq_left.2 ((aux_eq_lem_15647 n).ge.trans (tow.ge n))
  | succ q hq ih => rw [← ih, aux_sym_10834 q, sup_assoc, sup_eq_right.2 (aux_lem_5018 (Nat.cast_le.2 hq))]

def aux_decl_184 : aux_sym_223 where
  toAuxStruct262 := norm r h
  C ι _ := imC r ι
  fld_1412 ι _ := by
    rintro _ ⟨A, hA, rfl⟩
    exact ⟨.auxDef_11354 (fun _ => ⟨A, hA⟩) antitone_const, AuxNs3738.aux_eq_lem_4511 r _ _⟩
  bot_mem' ι _ := ⟨.aux_decl_417, AuxNs3738.aux_eq_lem_12167 r⟩
  matrix_fld_28 t _ := mem_of_matrix_lem_26 r t
  aux_sym_1331 t := by
    rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
    exact ⟨A.aux_sym_7234 B t, A.eq_of_matrix_lem_701 B r t⟩
  fld_1739 S hS T hT := by
    classical
    rw [matrix_eq_lem_157]
    exact (imC r _).supClosed (mem_of_matrix_lem_26 r _ hS) (mem_of_matrix_lem_26 r _ hT)
  aux_sym_9569 t _ _ := aux_sym_9569 r t
  aux_sym_7336 t ι _ := by
    rintro _ ⟨A, rfl⟩
    exact ⟨.auxDef_11354 _ (A.aux_lem_21979 (-t)), (AuxNs3738.aux_eq_lem_4511 r _ _).trans (aux_eq_lem_2162 r t A).symm⟩
  fld_178 t ι _ S := by
    obtain ⟨A, rfl⟩ := (auxDef_3347 r h ι).surjective S
    exact (aux_eq_lem_9276 r t A).trans (aux_eq_lem_4974 r h (-t) A rfl).symm
  aux_sym_2354 t ht ι _ := by
    rintro _ ⟨A, rfl⟩
    refine (aux_eq_lem_2162 r t A).trans_le (r.mono (A.aux_lem_21979 _) A.aux_lem_29256.anti fun q => ?_)
    have := h.chain t ht ι (N.shift (-t) ι (A.a q))
    rwa [← N.shift_add, add_neg_cancel, aux_lem_18303] at this
  aux_sym_8679 t φ ι _ := by
    rintro _ ⟨A, rfl⟩
    exact (congrArg _ (aux_eq_lem_2090 r φ)).trans ((aux_sym_8679 r t φ A).trans (congrArg (fun X => aux_sym_9569 r t (_ ⊔ X)) (aux_eq_lem_2090 r _).symm))
  fld_2495 φ ι _ := by
    rintro _ ⟨A, rfl⟩
    obtain ⟨b, hb, e⟩ := A.aux_lem_6461 r (auxDef_9026 N φ ι)
    exact ⟨b, hb, e.trans (congrArg _ (aux_eq_lem_2090 r φ).symm)⟩
  aux_sym_3789 := by
    rintro ι _ _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
    refine (A.i_sup_eq_lem_41 B r).trans (iSup_congr fun φ => ?_)
    rw [← aux_eq_lem_2090, ← r.N.aux_eq_lem_15046, ← sup_assoc]
    rfl
  limit S hS step := by
    obtain ⟨T, hT, e⟩ := aux_lem_376 r h S hS fun n => (step n).trans (congrArg _ (aux_eq_lem_2090 r n))
    exact ⟨T, hT, fun n => (congrArg _ (aux_eq_lem_2090 r n)).trans (e n)⟩
  tails := by
    rintro ι _ _ ⟨A, hA, rfl⟩
    refine (h.tails A hA).congr fun φ => ?_
    rw [← aux_eq_lem_16262 r A (aux_lem_13594 h (aux_mem_lem_1920 _)), ← aux_eq_lem_16262 r _ (aux_lem_13594 h hA), ← aux_eq_lem_2090, ← aux_eq_lem_2090]
    rfl

end aux_sym_4249.AuxNs1472

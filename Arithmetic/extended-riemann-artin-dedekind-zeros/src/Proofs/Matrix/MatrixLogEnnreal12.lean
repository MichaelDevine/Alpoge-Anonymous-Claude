module

public import Proofs.General.LogEnnrealNnreal4
public import Proofs.Finset.SubgroupFinsetFinsupp
public import Proofs.Measure.MeasureSubgroupFilter6
public import Proofs.General.AuxModule28

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs5466
open aux_sym_279

variable {A : aux_sym_279}

abbrev aux_sym_303 (a : AuxNs199 A) : AuxNs199 A →₀ ℤ := Finsupp.single a 1

inductive AuxNs6377 (A : aux_sym_279) : (AuxNs199 A →₀ ℤ) → ℝ → Prop
  | neg (t : AuxNs199 A) : AuxNs6377 A (-aux_sym_303 t) 0
  | step {U : A.M.Sub Unit} (hU : U ∈ A.aux_decl_72) :
      AuxNs6377 A (aux_sym_303 (aux_sym_205 U (aux_lem_27599 hU))) (-Real.binEntropy (aux_sym_3844.aux_sym_6360 U))
  | add (a b : AuxNs199 A) : AuxNs6377 A (aux_sym_303 (a + b) - (aux_sym_303 a + aux_sym_303 b)) 0
  | sub (a b : AuxNs199 A) : AuxNs6377 A (aux_sym_303 a + aux_sym_303 b - aux_sym_303 (a + b)) 0
  | aux_sym_4418 {ι κ : Type} [Fintype ι] [Fintype κ] {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec)
      {S : A.M.Sub ι} (h : A.AuxNs457 S) :
      AuxNs6377 A (aux_sym_303 (aux_sym_205 (aux_sym_4418 g S) (of_matrix_lem_316 _ h)) - aux_sym_303 (aux_sym_205 S h))
        (A.aux_sym_358 g S - aux_sym_3844.aux_sym_6360 S * Real.log (aux_sym_109 g) - matrixLogFinsetDef g)
  | cut {ι κ : Type} [Fintype ι] [Fintype κ] {S : A.M.Sub (ι ⊕ κ)} (h : A.AuxNs457 S) :
      AuxNs6377 A
        (aux_sym_303 (aux_sym_205 (flat S) (of_matrix_lem_107 _ h)) + aux_sym_303 (aux_sym_205 (aux_sym_8652 S) (of_matrix_lem_316 _ h))
          - aux_sym_303 (aux_sym_205 S h))
        (A.aux_sym_358 (aux_sym_2340 ι κ) S - Fintype.card (ι ⊕ κ) * Real.log 2)

theorem aux_mem_lem_400 (g : aux_sym_4202 aux_sym_247) {U : A.M.Sub Unit} (hU : U ∈ A.aux_decl_72) :
    (A.act.hom g).app Unit U ∈ A.aux_decl_72 := by
  obtain ⟨x, a, hx, rfl⟩ := hU
  exact ⟨_, a, hx.move g.2, A.aux_sym_9433 g x a hx⟩

def move (g : aux_sym_4202 aux_sym_247) : (AuxNs199 A →₀ ℤ) →+ (AuxNs199 A →₀ ℤ) := Finsupp.mapDomain.addMonoidHom (g • ·)

theorem aux_eq_lem_16448 (g : aux_sym_4202 aux_sym_247) (a : AuxNs199 A) : move g (aux_sym_303 a) = aux_sym_303 (g • a) :=
  Finsupp.mapDomain_single

theorem AuxNs6377.move (g : aux_sym_4202 aux_sym_247) {c : AuxNs199 A →₀ ℤ} {γ : ℝ} (h : AuxNs6377 A c γ) :
    AuxNs6377 A (move g c) γ := by
  cases h with
  | neg t => simpa only [map_neg, aux_eq_lem_16448] using AuxNs6377.neg (g • t)
  | step hU =>
    simpa only [aux_eq_lem_16448, aux_eq_lem_12340, AuxStruct53.fld_1840] using AuxNs6377.step (aux_mem_lem_400 g hU)
  | add a b => simpa only [map_sub, map_add, aux_eq_lem_16448, AuxNs199.aux_eq_lem_141] using AuxNs6377.add (g • a) _
  | sub a b => simpa only [map_sub, map_add, aux_eq_lem_16448, AuxNs199.aux_eq_lem_141] using AuxNs6377.sub (g • a) _
  | aux_sym_4418 hg h =>
    simpa only [map_sub, aux_eq_lem_16448, aux_eq_lem_12340, AuxStruct26.Hom.aux_sym_2216, aux_eq_lem_10667, AuxStruct53.fld_1840]
      using AuxNs6377.aux_sym_4418 hg (aux_lem_15512 g h)
  | cut h =>
    simpa only [map_sub, map_add, aux_eq_lem_16448, aux_eq_lem_12340, AuxStruct26.Hom.aux_sym_2216, AuxStruct26.Hom.matrix_fld_24, aux_eq_lem_10667]
      using AuxNs6377.cut (aux_lem_15512 g h)

def AuxNs2019 (A : aux_sym_279) : Type 1 := {r : (AuxNs199 A →₀ ℤ) × ℝ // AuxNs6377 A r.1 r.2}

instance : SMul (aux_sym_4202 aux_sym_247) (AuxNs2019 A) := ⟨fun g r => ⟨(move g r.1.1, r.1.2), r.2.move g⟩⟩

theorem aux_eq_lem_3549 (c : AuxNs199 A →₀ ℤ) : move 1 c = c := by
  simp [move]

theorem move_mul (g h : aux_sym_4202 aux_sym_247) (c : AuxNs199 A →₀ ℤ) : move (g * h) c = move g (move h c) := by
  simp only [move, Finsupp.mapDomain.addMonoidHom_apply, ← Finsupp.mapDomain_comp, mul_smul]
  rfl

instance : MulAction (aux_sym_4202 aux_sym_247) (AuxNs2019 A) where
  one_smul _ := Subtype.ext (Prod.ext (aux_eq_lem_3549 _) rfl)
  mul_smul g h _ := Subtype.ext (Prod.ext (move_mul g h _) rfl)

def toAuxStruct114 : (AuxNs199 A →₀ ℤ) →+ AuxStruct114 A := (Finsupp.linearCombination ℤ aux_sym_8744).toAddMonoidHom

theorem aux_eq_lem_14457 (a : AuxNs199 A) : toAuxStruct114 (aux_sym_303 a) = aux_sym_8744 a :=
  (Finsupp.linearCombination_single _ _ _).trans (one_smul _ _)

theorem AuxNs6377.aux_lem_16244 {c : AuxNs199 A →₀ ℤ} {γ : ℝ} (h : AuxNs6377 A c γ) : AuxNs718 (toAuxStruct114 c) γ := by
  cases h with
  | neg t => simpa only [map_neg, aux_eq_lem_14457] using AuxNs718.aux_sym_191 t
  | step hU => simpa only [aux_eq_lem_14457] using AuxNs718.aux_sym_2695 (AuxNs1531.aux_sym_302 hU)
  | add a b => simpa only [map_sub, map_add, aux_eq_lem_14457, sub_self] using AuxNs718.aux_sym_256 (A := A)
  | sub a b => simpa only [map_sub, map_add, aux_eq_lem_14457, sub_self] using AuxNs718.aux_sym_256 (A := A)
  | aux_sym_4418 hg h => simpa only [map_sub, aux_eq_lem_14457] using AuxNs718.aux_decl_385 (AuxNs231.aux_sym_4418 hg h)
  | cut h => simpa only [map_sub, map_add, aux_eq_lem_14457] using AuxNs718.aux_decl_385 (AuxNs231.aux_sym_23 h)

def aux_decl_325 (r : AuxNs2019 A) : AuxNs199 A →₀ ℤ := r.1.1

theorem aux_sym_10549 (n n' : AuxNs2019 A →₀ ℕ) :
    AuxNs4964.aux_sym_113 aux_decl_325 (n + n') = AuxNs4964.aux_sym_113 aux_decl_325 n + AuxNs4964.aux_sym_113 aux_decl_325 n' :=
  Finsupp.sum_add_index' (fun _ => zero_smul _ _) fun _ _ _ => add_smul _ _ _

theorem aux_lem_3686 (r : AuxNs2019 A) (k : ℕ) :
    AuxNs4964.aux_sym_113 aux_decl_325 (Finsupp.single r k) = k • aux_decl_325 r :=
  Finsupp.sum_single_index (zero_smul _ _)

theorem sum_lem_125 (n : AuxNs2019 A →₀ ℕ) :
    AuxNs718 (toAuxStruct114 (AuxNs4964.aux_sym_113 aux_decl_325 n)) (n.sum fun r k => (k : ℝ) * r.1.2) := by
  induction n using Finsupp.induction_linear with
  | zero => simpa [AuxNs4964.aux_sym_113] using AuxNs718.aux_sym_256 (A := A)
  | add n n' hn hn' =>
    rw [aux_sym_10549, map_add, Finsupp.sum_add_index' (by simp) fun _ _ _ => by push_cast; ring]
    exact hn.add hn'
  | single r k =>
    rw [aux_lem_3686, map_nsmul, Finsupp.sum_single_index (by simp)]
    exact r.2.aux_lem_16244.aux_lem_143 k

def AuxNs6764 (c : AuxNs199 A →₀ ℤ) : Prop := ∃ n, AuxNs4964.aux_sym_113 aux_decl_325 n = c

theorem AuxNs6377.aux_lem_7134 {c : AuxNs199 A →₀ ℤ} {γ : ℝ} (h : AuxNs6377 A c γ) : AuxNs6764 c :=
  ⟨Finsupp.single (⟨(c, γ), h⟩ : AuxNs2019 A) 1, (aux_lem_3686 _ 1).trans (one_smul _ _)⟩

theorem AuxNs6764.add {c c' : AuxNs199 A →₀ ℤ} (h : AuxNs6764 c) (h' : AuxNs6764 c') : AuxNs6764 (c + c') := by
  obtain ⟨n, rfl⟩ := h
  obtain ⟨n', rfl⟩ := h'
  exact ⟨n + n', aux_sym_10549 n n'⟩

theorem aux_lem_19413 (a : AuxNs199 A) : AuxNs6764 (aux_sym_303 a) := by
  refine AuxNs199.aux_sym_294 (fun ι _ S h => ?_) a
  refine of_matrix_lem_379 (P := fun ι _ S => ∀ h : A.AuxNs457 S, AuxNs6764 (aux_sym_303 (aux_sym_205 S h)))
    (fun U hU _ => (AuxNs6377.step hU).aux_lem_7134) ?_ ?_ ?_ ?_ h h
  · intro ι κ _ _ S S' hS hS' ih ih' _
    have e := (AuxNs6377.add (aux_sym_205 S hS) (aux_sym_205 S' hS')).aux_lem_7134.add ((ih hS).add (ih' hS'))
    rw [sub_add_cancel] at e
    exact e
  · intro ι κ _ _ e S hS ih h'
    rw [aux_eq_lem_13206 e hS h']
    exact ih hS
  · intro ι κ _ _ g S hS hg ih _
    have e := (AuxNs6377.aux_sym_4418 hg hS).aux_lem_7134.add (ih hS)
    rw [sub_add_cancel] at e
    exact e
  · intro ι κ _ _ S hS ih
    have e := (AuxNs6377.cut hS).aux_lem_7134.add (ih hS)
    rw [sub_add_cancel] at e
    refine ⟨fun _ => ?_, fun _ => ?_⟩
    · simpa only [add_neg_cancel_right] using
        e.add (AuxNs6377.neg (aux_sym_205 (aux_sym_8652 S) (of_matrix_lem_316 _ hS))).aux_lem_7134
    · simpa only [add_neg_cancel_comm] using
        e.add (AuxNs6377.neg (aux_sym_205 (flat S) (of_matrix_lem_107 _ hS))).aux_lem_7134

theorem aux_lem_3257 (A : aux_sym_279) : ∃ f : AuxNs199 A → ℝ, (∀ (g : aux_sym_4202 aux_sym_247) a, f (g • a) = f a) ∧
    ∃ φ : (AuxNs199 A →₀ ℤ) →+ ℝ, (∀ a, φ (aux_sym_303 a) = f a) ∧ ∀ c γ, AuxNs6377 A c γ → γ ≤ φ c := by
  obtain ⟨f, hf, hinv⟩ := AuxNs4964.sum_le_of_subgroup_finset_lem (G := aux_sym_4202 aux_sym_247) aux_sym_4202.aux_lem_21185
    (aux_decl_325 (A := A)) (fun r => r.1.2)
    (fun g _ _ => Finsupp.mapDomain_apply_of_injective (MulAction.injective g) _ _) (fun _ _ => rfl)
    (fun n hn => AuxNs718.aux_le_lem_99 (by simpa [hn] using sum_lem_125 n))
    aux_lem_19413 fun b => (AuxNs6377.neg b).aux_lem_7134
  refine ⟨f, hinv, (Finsupp.linearCombination ℤ f).toAddMonoidHom, fun a => by simp, ?_⟩
  intro c γ h
  simpa [Finsupp.linearCombination_apply, zsmul_eq_mul, aux_decl_325] using hf (⟨(c, γ), h⟩ : AuxNs2019 A)

end aux_sym_4249.AuxNs5466

module

public import Proofs.Finset.FinsetOptionSum4
public import Proofs.Norm.NormLogFinset

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs2819
open aux_sym_340
open Flat (aux_sym_9435)
variable {A B M ι κ : Type} [Fintype M] [Fintype ι] [Fintype κ] (F : Flat) {s G R : ℝ}

theorem exp_log_le_of_dist_lem_2 (a : aux_sym_10314) (v₀ : a.V) (c : a.X v₀ → M) [Nonempty M] (Y : M → aux_sym_10314) (hY : ∀ m, (Y
    m).T ≠ 0)
    (hR : 0 ≤ R) (hq : ∀ m v, dist ((Y m).y v) (a.y v₀) ≤ R) (hG : 0 < G) : (a.optionDef_2 v₀ c Y).ex F
        G ≤
      (a.auxDef_14259 v₀ fun x => (Y (c x)).aux_sym_9299 F).ex F G * Real.exp (Real.pi * R * Real.log (Fintype.card
          M) / G) := by
  classical
  have key := aux_sym_10314.exp_log_le_of_finset_lem_2 F a {v₀}
    (Function.update (β := fun v => a.X v → M) (fun _ _ => Classical.arbitrary M) v₀ c)
    (fun _ _ u hu w hw => by rw [mem_singleton.1 hu, mem_singleton.1 hw]) (mem_singleton_self v₀) Y
        hY hG
  rw [Function.update_self] at key
  have hV : aux_sym_9435 (Sum.elim (fun v : ({v₀} : Finset a.V) => a.y v) fun p : Σ m, (Y m).V => (Y p.1).y
      p.2) ≤
      Real.pi * R := by
    refine (le_of_dist_lem _ (fun _ => a.y v₀) hR ?_).trans_eq (by rw [aux_eq_zero_lem_1873, zero_add])
    rintro (⟨v, aux_sym_6589⟩ | ⟨m, v⟩)
    · simpa [mem_singleton.1 aux_sym_6589] using hR
    · exact hq m v
  have h0 := aux_sym_7701 fun v : ({v₀} : Finset a.V) => a.y v
  have hl := Real.log_natCast_nonneg (Fintype.card M)
  refine key.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (aux_sym_10314.aux_le_lem_863 ..))
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hl) hG.le

open Classical in
def aux_sym_8526 (Y : M → aux_sym_10314) : aux_sym_340 M where
  L := Σ m, (Y m).V
  X p := Option ((Y p.1).X p.2)
  T m := aux_sym_10314.aux_sym_1333 (X := fun m => (Y m).X) m (Y m).T
  d p := (Y p.1).y p.2
  wt p o := o.elim 0 ((Y p.1).wt p.2)
  aux_sym_6643 := 0

def auxDef_11067 (Y : M → aux_sym_10314) (m : M) (y : ∀ v, (Y m).X v) : ∀ p, (aux_sym_8526 Y).X p :=
  fun p => aux_sym_240 (fun m => auxDef_216 (Y m)) m y (some p)

theorem sum_eq_lem_43 (Y : M → aux_sym_10314) (m : M) (z) : (aux_sym_8526 Y).T m z = ∑ y, aux_sym_4076 (z = auxDef_11067 Y m y) * (Y m).T y :=
    by
  have key := sum_eq_lem_139 (fun m => auxDef_216 (Y m)) (m, ()) fun | none => m | some p => z p
  refine ((ite_eq_left rfl).symm.trans key).trans (sum_congr rfl fun y _ => ?_)
  refine congrArg (aux_sym_4076 · * _) (propext ⟨fun h => funext fun p => congrFun h (some p), ?_⟩)
  rintro rfl
  funext o
  cases o <;> rfl

theorem aux_eq_lem_6063 (Y : M → aux_sym_10314) (m : M) (y) : (Y m).aux_sym_6643 + (aux_sym_8526 Y).aux_decl_350 (auxDef_11067 Y m y) = (Y m).aux_decl_350 y
    := by
  have h := Fintype.sum_option fun o => (aux_sym_7739 fun m => auxDef_216 (Y m)).wt o (aux_sym_240 _ m y o)
  refine Eq.trans ?_ (aux_eq_lem_4136 (a := fun m => auxDef_216 (Y m)) y)
  exact (add_assoc ..).symm.trans (congrArg (· + (0 : ℝ)) h.symm)

theorem aux_eq_lem_7458 (a : ι → aux_sym_340 A) (g : ι → ℝ) (z) :
    (aux_sym_7739 fun i => (a i).up (g i)).aux_decl_350 z = (aux_sym_7739 a).aux_decl_350 z + g (z none) := by
  have h1 := Fintype.sum_option fun o => (aux_sym_7739 fun i => (a i).up (g i)).wt o (z o)
  have h2 := Fintype.sum_option fun o => (aux_sym_7739 a).wt o (z o)
  refine (add_zero _).trans (h1.trans (Eq.symm ?_))
  exact (congrArg (· + g (z none)) ((add_zero _).trans h2)).trans (add_right_comm ..)

variable (a : ι → aux_sym_340 A) (c : ι → M) (Y : M → aux_sym_10314)

def aux_sym_8914 : aux_sym_340 (ι × A) := ((aux_sym_7739 fun i => (a i).up (Y (c i)).aux_sym_6643).mul (aux_sym_8526 Y)).aux_sym_254 fun ω => (ω, c
    ω.1)

theorem aux_lem_2443 (hc : ∀ i j, (Y (c j)).V → c j = c i → j = i) :
    (aux_sym_7739 fun i => aux_sym_5309 (a i) (Y (c i))).Loc (aux_sym_8914 a c Y) := by
  refine of_sum_lem_32 (e := aux_sym_8914 a c Y)
    (fun i y => Sum.rec (aux_sym_240 a i fun l => y (.inl l)) (auxDef_11067 Y (c i) fun v => y (.inr v))) (fun ω
        x => ?_)
    (fun i y => ?_) (fun x => fun | none => x (.inl none) | some ⟨i, .inl l⟩ => x (.inl (some ⟨i,
        l⟩))
                                  | some ⟨i, .inr v⟩ => x (.inr ⟨c i, v⟩)) ?_
    fun i y => (aux_iff_lem_908 _).2 ⟨rfl, ?_, ?_⟩
  · refine (congrArg₂ (· * ·) (sum_eq_lem_139 a ω fun l => x (.inl l)) (sum_eq_lem_43 Y (c ω.1) fun l => x (.inr
      l))).trans
      ((sum_eq_lem_922 (X := (aux_sym_5309 (a ω.1) (Y (c ω.1))).X) _ _).symm.trans (sum_congr rfl fun y _ =>
          ?_))
    refine (mul_mul_mul_comm ..).trans (congrArg (· * _) ((aux_eq_lem_3210 ..).symm.trans (congrArg aux_sym_4076
        (propext ?_))))
    refine ⟨fun h => funext ?_, by rintro rfl; exact ⟨rfl, rfl⟩⟩
    rintro (l | l)
    exacts [congrFun h.1 l, congrFun h.2 l]
  · refine Eq.ge ((aux_eq_lem_16271 (aux_sym_7739 fun i => (a i).up (Y (c i)).aux_sym_6643) (aux_sym_8526 Y) _).trans ?_)
    refine (congrArg (· + _) (aux_eq_lem_7458 a (fun i => (Y (c i)).aux_sym_6643) (aux_sym_240 a i fun l => y (.inl
        l)))).trans ?_
    exact (add_assoc ..).trans ((congrArg₂ (· + ·) (aux_eq_lem_4136 _) (aux_eq_lem_6063 ..)).trans (aux_eq_lem_12000
        ..).symm)
  · rintro (_ | ⟨i, l | v⟩) x x' h
    exacts [h (.inl none) rfl, h (.inl (some ⟨i, l⟩)) rfl, h (.inr ⟨c i, v⟩) rfl]
  · rintro j (l | v) hj
    exacts [aux_lem_28492 _ hj l, aux_lem_28492 (a := fun m => auxDef_216 (Y m)) _ (mt (hc i j v) hj) v]
  · rintro (l | v)
    exacts [aux_sym_8029 _ l, aux_sym_8029 (a := fun m => auxDef_216 (Y m)) _ v]

variable [Fintype A] [Fintype B]

theorem aux_lem_31299 (t : aux_sym_340 B) (k : B → ι × A → ℚ) :
    (aux_sym_307 s t (aux_sym_8914 a c Y) k).aux_sym_7606 ((aux_sym_307 s t (aux_sym_7739 a) k).optionDef_2 (.inr none) c Y) := by
  refine aux_sym_10314.aux_sym_7606.of_prod_lem
    (fun | .inl (.inl l) => .inl l | .inl (.inr l) => .inr (.inl l) | .inr p => .inr (.inr p)) ?_
    (fun _ _ => 1) (fun | .inl (.inl _) => id | .inl (.inr _) => id | .inr _ => id) (fun z => ?_)
        fun z _ => ?_
  · rintro ((l | l) | l) <;> rfl
  · rw [prod_const_one, one_mul]
    refine Eq.symm ((sum_mul ..).trans (sum_congr rfl fun β _ => (sum_mul ..).trans (sum_congr rfl
        fun α _ => ?_)))
    refine (mul_assoc ..).trans (congrArg _ ?_)
    by_cases h : z (.inr (.inl none)) = α.1
    · exact congrArg (fun i => _ * (aux_sym_8526 Y).T (c i) fun p => z (.inr (.inr p))) h
    · have h0 := aux_eq_zero_lem_1158 (a := a) (z := fun l => z (.inr (.inl l))) h
      exact (mul_eq_zero_of_left h0 _).trans (mul_eq_zero_of_left h0 _).symm
  · refine Eq.le ((aux_eq_lem_432 ..).trans (Eq.symm ((AuxNs1794.sum_lem_51 ..).trans
      ((congrArg (· + _) (aux_eq_lem_432 ..)).trans ?_))))
    refine (add_assoc ..).trans (congrArg _ (Eq.symm ((aux_eq_lem_16271 _ (aux_sym_8526 Y) _).trans ?_)))
    exact (congrArg (· + _) (aux_eq_lem_7458 a (fun i => (Y (c i)).aux_sym_6643) _)).trans
      ((add_assoc ..).trans (congrArg _ (congrArg _ (add_zero _))))

theorem exp_log_le_of_norm_lem [Nonempty M] (t : aux_sym_340 B) (k : B → ι × A → ℚ) (hc : ∀ i j, (Y (c j)).V → c j
    = c i → j = i)
    (hY : ∀ m, (Y m).T ≠ 0) (hR : 0 ≤ R) (hq : ∀ m v, ‖(Y m).y v‖ ≤ R) (hG : 0 < G) :
    (aux_sym_307 s t (aux_sym_7739 fun i => aux_sym_5309 (a i) (Y (c i))) k).ex F G ≤
      (aux_sym_307 s t (aux_sym_7739 fun i => (a i).up ((Y (c i)).aux_sym_9299 F)) k).ex F G *
        Real.exp (Real.pi * R * Real.log (Fintype.card M) / G) := by
  have h_step_12344 : ((aux_sym_307 s t (aux_sym_7739 a) k).auxDef_14259 (.inr none) fun x => (Y (c x)).aux_sym_9299 F).aux_sym_7606
      (aux_sym_307 s t (aux_sym_7739 fun i => (a i).up ((Y (c i)).aux_sym_9299 F)) k) := by
    refine aux_sym_10314.aux_sym_7606.of_prod_lem id (fun _ => rfl) (fun _ _ => 1) (fun _ => id) (fun z => ?_) fun z _ =>
        ?_
    · rw [prod_const_one, one_mul]
      rfl
    · refine ((AuxNs1794.aux_eq_lem_8777 ..).trans ((congrArg (· + _) (aux_eq_lem_432 ..)).trans
        ((add_assoc ..).trans ?_))).le
      exact Eq.symm ((aux_eq_lem_432 ..).trans (congrArg _ (aux_eq_lem_7458 a (fun i => (Y (c i)).aux_sym_9299 F) _)))
  have step := (aux_lem_33094 (s := s) (Loc.aux_sym_169 t) (aux_lem_2443 a c Y hc) k).aux_sym_4418.trans (aux_lem_31299 a
      c Y t k)
  have aux_sym_3679 := exp_log_le_of_dist_lem_2 F (aux_sym_307 s t (aux_sym_7739 a) k) (.inr none) c Y hY hR
    (fun m v => (dist_zero_right _).trans_le (hq m v)) hG
  exact ((step.aux_lem_7908 F hG).trans aux_sym_3679).trans
    (mul_le_mul_of_nonneg_right (aux_sym_10314.aux_sym_7606.aux_lem_7908 F h_step_12344 hG) (Real.exp_pos _).le)

private def aux_sym_62 : aux_sym_10314 := { aux_sym_10314.aux_sym_303 Unit (Empty.elim : Empty → AuxNs119) with T := fun _ => 1 }

private theorem aux_lem_12571 (e : aux_sym_340 A) : e.aux_sym_7606 (aux_sym_5309 e aux_sym_62) := by
  refine aux_sym_7606.of_prod_lem (Sum.elim id Empty.elim) (Sum.rec (fun _ => rfl) fun v => v.elim)
    (fun l => Or.inr ⟨.inl l, rfl⟩) (fun _ _ => 1) (Sum.rec (fun _ => id) fun v => v.elim) (fun ω z
        => ?_)
    fun ω z _ => ?_
  · rw [prod_const_one, one_mul]
    exact (mul_one _).symm
  · exact Eq.ge ((aux_eq_lem_12000 ..).trans ((congrArg _ ((add_zero _).trans sum_const_zero)).trans
      (add_zero _)))

omit [Fintype A] in
private theorem aux_lem_7278 (e : aux_sym_340 A) (c c' : ℝ) : (e.up c).up c' = e.up (c + c') :=
  congrArg (fun w => { e with aux_sym_6643 := w }) (add_assoc ..)

theorem exp_log_le_of_matrix_lem_4 {r r' : aux_sym_340 A} {Y : aux_sym_10314} (h : r'.aux_sym_7606 (aux_sym_5309 r Y)) (hY : Y.T ≠ 0) (hR : 0
    ≤ R)
    (hq : ∀ v, ‖Y.y v‖ ≤ R) (hG : 0 < G) (w : ℝ) (b : κ → aux_sym_340 A) (a : ι → aux_sym_340 A) (m : Matrix
        (Option κ) ι ℚ) :
    (aux_sym_5631 s (fun o => o.elim (r'.up w) b) a m).ex F G ≤
      (aux_sym_5631 s (fun o => o.elim (r.up (w + Y.aux_sym_9299 F)) b) a m).ex F G * Real.exp (Real.pi * R *
          Real.log 2 / G) := by
  have h1 : aux_sym_62.T ≠ 0 := Function.ne_iff.2 ⟨fun _ => (), one_ne_zero⟩
  have h2 : aux_sym_62.aux_sym_9299 F = 0 := AuxNs1794.aux_eq_lem_15715 F ⟨Empty.elim⟩ h1
  have key := exp_log_le_of_norm_lem F (s := -s) (fun o : Option κ => o.elim (r.up w) b) Option.isSome
    (fun μ => cond μ aux_sym_62 Y) (aux_sym_7739 a) (fun α β => aux_sym_4076 (β.2 = α.2) * m β.1 α.1)
    (by rintro (_ | i) (_ | j) v aux_sym_6589; exacts [rfl, v.elim, absurd aux_sym_6589 Bool.false_ne_true, v.elim])
    (by rintro (_ | _); exacts [hY, h1]) hR (by rintro (_ | _) v; exacts [hq v, v.elim]) hG
  rw [← aux_eq_lem_13785, ← aux_eq_lem_13785, Fintype.card_bool, Nat.cast_ofNat] at key
  rw [log_card_eq_of_matrix_lem, log_card_eq_of_matrix_lem, aux_sym_10314.aux_eq_lem_1656, aux_sym_10314.aux_eq_lem_1656, mul_assoc]
  refine mul_le_mul_of_nonneg_left (((aux_lem_6026 (aux_lem_32173 ?_) (aux_sym_7606.aux_sym_169 _) _).aux_lem_7908 F hG).trans
      (key.trans
    (mul_le_mul_of_nonneg_right ((aux_lem_6026 (aux_lem_32173 ?_) (aux_sym_7606.aux_sym_169 _) _).aux_lem_7908 F hG) (Real.exp_pos
        _).le)))
    (Real.exp_pos _).le
  · rintro (_ | k)
    exacts [aux_eq_lem_10766 r Y w ▸ h.up le_rfl, aux_lem_12571 _]
  · rintro (_ | k)
    · exact aux_lem_7278 r w _ ▸ aux_sym_7606.aux_sym_169 _
    · simpa [aux_sym_340.up, h2] using aux_sym_7606.aux_sym_169 (b k)

end aux_sym_4249.AuxNs65.AuxNs2819

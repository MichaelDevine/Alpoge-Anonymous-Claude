module

public import Proofs.WittVector.WittPrimeFilter3
public import Proofs.Submodule.SubmoduleLinearMapZmod18
public import Proofs.Submodule.SubmoduleLinearMapZmodIff2
public import Proofs.Measure.MeasureTendstoNhdsDefs3
public import Proofs.General.NnrealEq13
public import Proofs.Topology.TendstoNhdsFilter25
public import Proofs.Measure.MeasureFilterContinuousEq3
public import Proofs.Measure.MeasurePrimeFilter14
public import Proofs.Measure.MeasureZmodPrime81
public import Proofs.Measure.MeasureSubmoduleLinearMap17
public import Proofs.Measure.MeasureAlgHomSubgroup2
public import Proofs.Measure.MeasureSubmodulePrime2

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs36
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096 aux_sym_10207.AuxNs2450
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253)

namespace AuxNs4557
variable {p m : ℕ}

theorem eq_zero_of_zmod_lem_41 {a : aux_sym_7019 p m} (ha : auxDef_11798 a) {c : ZMod (p ^ (m + 1))} (h : c • a = 0) : c = 0 := by
  obtain ⟨g, rfl⟩ := ha
  have e : g.1 (c • aux_sym_253 0) = g.1 0 := by rw [map_smul, map_zero]; exact h
  simpa using DFunLike.congr_fun (g.1.injective e) 0

theorem aux_eq_lem_5708 {a : aux_sym_7019 p m} (h0 : a 0 = 0) (j : ℕ) : aux_sym_251 (aux_sym_253 0) ⊓ aux_decl_292 a j = ⊥ := by
  refine eq_bot_iff.2 fun x hx => ?_
  obtain ⟨hx₁, hx₂⟩ := Submodule.mem_inf.1 hx
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx₁
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1 hx₂
  have e := DFunLike.congr_fun hd 0
  simp [h0] at e
  simp [← e]

variable [Fact p.Prime]

theorem zmod_eq_lem_98 {a : aux_sym_7019 p m} (h0 : a 0 = 0) (ha : auxDef_11798 a) {j : ℕ} (hj : j ≤ m + 1) :
    aux_sym_251 (aux_sym_253 0 + (p : ZMod (p ^ (m + 1))) ^ (m + 1 - j) • a) ⊓ aux_sym_251 (aux_sym_253 0) = aux_decl_292 (aux_sym_253 0) (m + 1 - j) := by
  set b := (p : ZMod (p ^ (m + 1))) ^ (m + 1 - j) • a with hb
  have kill : (p : ZMod (p ^ (m + 1))) ^ j • b = 0 := by
    rw [hb, smul_smul, ← pow_add, Nat.add_sub_cancel' hj, SubmoduleLinearMapNs8.aux_eq_zero_lem_14 le_rfl, zero_smul]
  rw [aux_decl_292, Nat.sub_sub_self hj]
  refine le_antisymm (fun x hx => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)
  · obtain ⟨hx₁, hx₂⟩ := Submodule.mem_inf.1 hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx₁
    have hcb : c • b ∈ aux_sym_251 (aux_sym_253 0) ⊓ aux_decl_292 a j := by
      refine Submodule.mem_inf.2 ⟨?_, Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)⟩
      have := Submodule.sub_mem _ hx₂ (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self (aux_sym_253 0 : aux_sym_7019 p m)))
      rwa [smul_add, add_sub_cancel_left] at this
    rw [aux_eq_lem_5708 h0, Submodule.mem_bot, hb, smul_smul] at hcb
    have hc := eq_zero_of_zmod_lem_41 ha hcb
    rw [mul_comm, ← SubmoduleLinearMapNs8.zmod_iff_lem_14, SubmoduleLinearMapNs8.zmod_iff_lem le_rfl, Nat.sub_sub_self hj] at hc
    obtain ⟨d, rfl⟩ := hc
    rw [smul_add, mul_comm _ d, mul_smul, mul_smul, kill, _root_.smul_zero, add_zero]
    exact Submodule.smul_mem _ d (Submodule.mem_span_singleton_self _)
  · refine Submodule.mem_inf.2 ⟨?_, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)⟩
    have := Submodule.smul_mem (aux_sym_251 (aux_sym_253 0 + b)) ((p : ZMod (p ^ (m + 1))) ^ j) (Submodule.mem_span_singleton_self _)
    rwa [smul_add, kill, add_zero] at this

theorem zmod_lem_7 (a : aux_sym_7019 p m) (k : ℕ) :
    (auxDef_546 ((p : ZMod (p ^ (m + 1))) ^ k • a)).aux_decl_141 (m + 1) ((p : AuxNs265 p) ^ k • auxDef_546 a) := by
  intro l
  set n := p ^ k * (a l).val with hn
  have cast : ((p : ZMod (p ^ (m + 1))) ^ k • a) l = (n : ZMod (p ^ (m + 1))) := by
    simp [hn]
  have e : (n : AuxNs265 p) = ((p ^ (m + 1) : ℕ) : AuxNs265 p) * (n / p ^ (m + 1) : ℕ) + (n % p ^ (m + 1) : ℕ) := by
    rw [← Nat.cast_mul, ← Nat.cast_add, Nat.div_add_mod]
  have e' : (p : AuxNs265 p) ^ k * ((a l).val : AuxNs265 p) = n := by simp [hn]
  refine ⟨-((n / p ^ (m + 1) : ℕ) : AuxNs265 p), ?_⟩
  simp only [auxDef_546, Finsupp.mapRange_apply, Finsupp.smul_apply, smul_eq_mul, cast, ZMod.val_natCast, e', e]
  push_cast
  ring

variable {Ω : aux_sym_3844.{0} (aux_sym_7932 p)} {κ : ℝ} {X : AuxNs2134 m Ω κ}

theorem aux_eq_lem_12921 {b : aux_sym_7019 p m} (hb : b 0 = 0) (D : ℕ) :
    X.aux_sym_9569 D (listDef_31 D [(b, 1)]) = X.ζ (aux_sym_251 (aux_sym_253 0 + b)) := by
  have h1 : Units.mk0 (1 : aux_sym_7932 p) one_ne_zero = 1 := Units.ext rfl
  have hr : auxDef_13542 (p := p) D 1 = 1 := map_one (iterateFrobeniusEquiv (aux_sym_7932 p) p D).symm
  simp only [listDef_31, List.map_cons, List.map_nil, hr, AuxNs2134.aux_sym_9569, AuxNs2134.aux_sym_10449, List.prod_cons, List.prod_nil, mul_one]
  rw [AuxNs2134.aux_sym_9676, dite_eq_right one_ne_zero, h1, map_one, inv_one, map_one, one_mul, mul_one,
    X.aux_eq_lem_3935 _ (Or.inl (Submodule.fg_span_singleton _)), aux_eq_lem_11027, aux_eq_lem_14912, Finsupp.single_eq_same, one_smul,
    Finsupp.erase_of_notMem_support (by simpa using hb)]

theorem aux_sym_10726 (hL : AuxNs3848) (O : WittListStruct X) {a : aux_sym_7019 p m} (h0 : a 0 = 0) (k : ℕ) :
    O.pt ((p : AuxNs265 p) ^ k • auxDef_546 a) = X.ζ (aux_sym_251 (aux_sym_253 0 + (p : ZMod (p ^ (m + 1))) ^ k • a)) := by
  set b := (p : ZMod (p ^ (m + 1))) ^ k • a with aux_sym_7917
  have hb : b 0 = 0 := by simp [aux_sym_7917, h0]
  have hw : (wittListSumDef [(b, (1 : aux_sym_7932 p))]).aux_decl_141 (m + 1) ((p : AuxNs265 p) ^ k • auxDef_546 a) := by
    simpa [wittListSumDef] using zmod_lem_7 a k
  have lim := O.word [(b, 1)] _ (by simpa using hb) hw
  have const : eventuallyFilterDef_6 p (fun D => X.aux_sym_9569 D (listDef_31 D [(b, 1)])) (X.ζ (aux_sym_251 (aux_sym_253 0 + b))) :=
    ⟨0, .of_forall fun D => by dsimp only; rw [aux_eq_lem_12921 hb]; exact aux_sym_7087.aux_sym_169 _ (zero_div _).ge⟩
  exact (hL p Ω _).2.1 _ _ lim const

end AuxNs4557

open AuxNs4557 in
theorem aux_lem_11390 : AuxNs4557 := by
  intro hL p _ m Ω κ X O a j h0 ha hj
  set b := (p : ZMod (p ^ (m + 1))) ^ (m + 1 - j) • a with aux_sym_7917
  have fg : ∀ v : aux_sym_7019 p m, AuxNs3625 (aux_sym_251 v) := fun v => Or.inl (Submodule.fg_span_singleton v)
  have hE : aux_decl_292 (aux_sym_253 0 : aux_sym_7019 p m) (m + 1 - j) ≤ aux_sym_251 (aux_sym_253 0) :=
    (Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  have aux_sym_9193 := aux_eq_lem_5708 h0 j
  refine ⟨AuxNs2134.Over.zeta (X := X) (show AuxNs6004 1 0 (aux_decl_292 a j) from Or.inl ⟨Submodule.fg_span_singleton _, ?_⟩), ?_⟩
  · exact (Submodule.span_singleton_le_iff_mem _ _).2 (aux_iff_lem_1533.2 (by simp [h0]))
  have hLE : aux_decl_292 a j ⊓ aux_decl_292 (aux_sym_253 0 : aux_sym_7019 p m) (m + 1 - j) = ⊥ :=
    eq_bot_iff.2 (aux_sym_9193 ▸ le_inf (inf_le_right.trans hE) inf_le_left)
  have hsup : aux_decl_292 a j ⊔ aux_decl_292 (aux_sym_253 0 : aux_sym_7019 p m) (m + 1 - j) ⊔ aux_sym_251 (aux_sym_253 0) = aux_sym_251 (aux_sym_253 0 + b) ⊔ aux_sym_251 (aux_sym_253 0) := by
    rw [sup_assoc, sup_eq_right.2 hE]
    refine le_antisymm (sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 ?_) le_sup_right)
      (sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 ?_) le_sup_right)
    · have := Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self (aux_sym_253 0 + b)))
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self (aux_sym_253 0 : aux_sym_7019 p m)) :
          (aux_sym_253 0 : aux_sym_7019 p m) ∈ aux_sym_251 (aux_sym_253 0 + b) ⊔ aux_sym_251 (aux_sym_253 0))
      rwa [add_sub_cancel_left] at this
    · exact Submodule.add_mem _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
        (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
  have hinf : (aux_decl_292 a j ⊔ aux_decl_292 (aux_sym_253 0 : aux_sym_7019 p m) (m + 1 - j)) ⊓ aux_sym_251 (aux_sym_253 0) = aux_decl_292 (aux_sym_253 0 : aux_sym_7019 p m) (m + 1 - j) := by
    rw [sup_comm, sup_inf_assoc_of_le _ hE, inf_comm, aux_sym_9193, sup_bot_eq]
  rw [X.aux_sym_8186.mod (aux_decl_292 a j) (aux_decl_292 (aux_sym_253 0 : aux_sym_7019 p m) (m + 1 - j)) (fg _) (fg _), hLE, X.aux_sym_8186.bot, aux_sym_4274,
    X.aux_sym_8186.mod (aux_decl_292 a j ⊔ aux_decl_292 (aux_sym_253 0 : aux_sym_7019 p m) (m + 1 - j)) (aux_sym_251 (aux_sym_253 0 : aux_sym_7019 p m)) (.inl ((Submodule.fg_span_singleton _).sup (Submodule.fg_span_singleton _))) (fg _),
    aux_sym_10726 hL O h0, X.aux_sym_8186.mod (aux_sym_251 (aux_sym_253 0 + b)) (aux_sym_251 (aux_sym_253 0 : aux_sym_7019 p m)) (fg _) (fg _), hsup, hinf, zmod_eq_lem_98 h0 ha hj]

end aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs36

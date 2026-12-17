import Proofs.WittVector.WittSubmoduleZmod
import Proofs.LinearMap.LinearMapZmodPrimeEq

section

open Filter
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs36
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096 aux_sym_5167.aux_sym_10058
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253)

namespace AuxNs3027

theorem aux_lem_1299 {p : ℕ} [Fact p.Prime] {n : ℕ} {u v w : AuxNs5926 p} (huv : u.aux_decl_141 n v)
    (hvw : v.aux_decl_141 n w) : u.aux_decl_141 n w := fun l => by
  have h := dvd_add (huv l) (hvw l)
  rwa [sub_add_sub_cancel] at h

end AuxNs3027

theorem aux_lem_23565 : AuxNs3027 := by
  intro h_step_53029 h_step_11673 p _ m Ω κ X O w w' hw _ hc
  obtain ⟨u, hu, huw⟩ := h_step_11673 p m w hw
  exact (h_step_53029 p Ω _).2.1 _ _ (O.word u w hu huw) (O.word u w' hu (AuxNs3027.aux_lem_1299 huw hc))

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs36

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs36
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096 aux_sym_5167.aux_sym_10058
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253)

namespace AuxNs4557
variable {p m : ℕ}

theorem eq_zero_of_zmod_lem_41 {a : aux_sym_7019 p m} (ha : auxDef_11798 a) {c : ZMod (p ^ (m + 1))} (h : c • a = 0) :
    c = 0 := by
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
      have := Submodule.sub_mem _ hx₂ (Submodule.smul_mem _ c
          (Submodule.mem_span_singleton_self (aux_sym_253 0 : aux_sym_7019 p m)))
      rwa [smul_add, add_sub_cancel_left] at this
    rw [aux_eq_lem_5708 h0, Submodule.mem_bot, hb, smul_smul] at hcb
    have hc := eq_zero_of_zmod_lem_41 ha hcb
    rw [mul_comm, ← SubmoduleLinearMapNs8.zmod_iff_lem_14, SubmoduleLinearMapNs8.zmod_iff_lem le_rfl, Nat.sub_sub_self hj] at hc
    obtain ⟨d, rfl⟩ := hc
    rw [smul_add, mul_comm _ d, mul_smul, mul_smul, kill, _root_.smul_zero, add_zero]
    exact Submodule.smul_mem _ d (Submodule.mem_span_singleton_self _)
  · refine Submodule.mem_inf.2 ⟨?_, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)⟩
    have := Submodule.smul_mem (aux_sym_251 (aux_sym_253 0 + b)) ((p : ZMod (p ^ (m + 1))) ^ j)
        (Submodule.mem_span_singleton_self _)
    rwa [smul_add, kill, add_zero] at this

theorem zmod_lem_7 (a : aux_sym_7019 p m) (k : ℕ) :
    (auxDef_546 ((p : ZMod (p ^ (m + 1))) ^ k • a)).aux_decl_141 (m + 1) ((p : AuxNs265 p) ^ k • auxDef_546 a) := by
  intro l
  set n := p ^ k * (a l).val with hn
  have cast : ((p : ZMod (p ^ (m + 1))) ^ k • a) l = (n : ZMod (p ^ (m + 1))) := by
    simp [hn]
  have e : (n : AuxNs265 p) = ((p ^ (m + 1) : ℕ) : AuxNs265 p) * (n / p ^ (m + 1) : ℕ) +
      (n % p ^ (m + 1) : ℕ) := by
    rw [← Nat.cast_mul, ← Nat.cast_add, Nat.div_add_mod]
  have e' : (p : AuxNs265 p) ^ k * ((a l).val : AuxNs265 p) = n := by simp [hn]
  refine ⟨-((n / p ^ (m + 1) : ℕ) : AuxNs265 p), ?_⟩
  simp only [auxDef_546, Finsupp.mapRange_apply, Finsupp.smul_apply, smul_eq_mul, cast,
      ZMod.val_natCast, e', e]
  push_cast
  ring

variable {Ω : aux_sym_3844.{0} (aux_sym_7932 p)} {κ : ℝ} {X : AuxNs2134 m Ω κ}

theorem aux_eq_lem_12921 {b : aux_sym_7019 p m} (hb : b 0 = 0) (D : ℕ) :
    X.aux_sym_9569 D (listDef_31 D [(b, 1)]) = X.ζ (aux_sym_251 (aux_sym_253 0 + b)) := by
  have h1 : Units.mk0 (1 : aux_sym_7932 p) one_ne_zero = 1 := Units.ext rfl
  have hr : auxDef_13542 (p := p) D 1 = 1 := map_one (iterateFrobeniusEquiv (aux_sym_7932 p) p D).symm
  simp only [listDef_31, List.map_cons, List.map_nil, hr, AuxNs2134.aux_sym_9569, AuxNs2134.aux_sym_10449, List.prod_cons,
      List.prod_nil, mul_one]
  rw [AuxNs2134.aux_sym_9676, dite_eq_right one_ne_zero, h1, map_one, inv_one, map_one, one_mul, mul_one,
    X.aux_eq_lem_3935 _ (Or.inl (Submodule.fg_span_singleton _)), aux_eq_lem_11027, aux_eq_lem_14912, Finsupp.single_eq_same,
        one_smul,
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
    (Submodule.span_singleton_le_iff_mem _ _).2
        (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  have aux_sym_9193 := aux_eq_lem_5708 h0 j
  refine ⟨AuxNs2134.Over.zeta (X := X) (show AuxNs6004 1 0 (aux_decl_292 a j) from Or.inl
      ⟨Submodule.fg_span_singleton _, ?_⟩), ?_⟩
  · exact (Submodule.span_singleton_le_iff_mem _ _).2 (aux_iff_lem_1533.2 (by simp [h0]))
  have hLE : aux_decl_292 a j ⊓ aux_decl_292 (aux_sym_253 0 : aux_sym_7019 p m) (m + 1 - j) = ⊥ :=
    eq_bot_iff.2 (aux_sym_9193 ▸ le_inf (inf_le_right.trans hE) inf_le_left)
  have hsup : aux_decl_292 a j ⊔ aux_decl_292 (aux_sym_253 0 : aux_sym_7019 p m) (m + 1 - j) ⊔ aux_sym_251 (aux_sym_253 0) = aux_sym_251 (aux_sym_253 0 + b) ⊔ aux_sym_251 (aux_sym_253 0) := by
    rw [sup_assoc, sup_eq_right.2 hE]
    refine le_antisymm (sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 ?_) le_sup_right)
      (sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 ?_) le_sup_right)
    · have := Submodule.sub_mem _ (Submodule.mem_sup_left
          (Submodule.mem_span_singleton_self (aux_sym_253 0 + b)))
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self (aux_sym_253 0 : aux_sym_7019 p m)) :
          (aux_sym_253 0 : aux_sym_7019 p m) ∈ aux_sym_251 (aux_sym_253 0 + b) ⊔ aux_sym_251 (aux_sym_253 0))
      rwa [add_sub_cancel_left] at this
    · exact Submodule.add_mem _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
        (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
  have hinf : (aux_decl_292 a j ⊔ aux_decl_292 (aux_sym_253 0 : aux_sym_7019 p m) (m + 1 - j)) ⊓ aux_sym_251 (aux_sym_253 0) =
      aux_decl_292 (aux_sym_253 0 : aux_sym_7019 p m) (m + 1 - j) := by
    rw [sup_comm, sup_inf_assoc_of_le _ hE, inf_comm, aux_sym_9193, sup_bot_eq]
  rw [X.aux_sym_8186.mod (aux_decl_292 a j) (aux_decl_292 (aux_sym_253 0 : aux_sym_7019 p m) (m + 1 - j)) (fg _) (fg _), hLE, X.aux_sym_8186.bot, aux_sym_4274,
    X.aux_sym_8186.mod (aux_decl_292 a j ⊔ aux_decl_292 (aux_sym_253 0 : aux_sym_7019 p m) (m + 1 - j)) (aux_sym_251 (aux_sym_253 0 : aux_sym_7019 p m))
        (.inl ((Submodule.fg_span_singleton _).sup (Submodule.fg_span_singleton _))) (fg _),
    aux_sym_10726 hL O h0, X.aux_sym_8186.mod (aux_sym_251 (aux_sym_253 0 + b)) (aux_sym_251 (aux_sym_253 0 : aux_sym_7019 p m)) (fg _) (fg _), hsup, hinf,
        zmod_eq_lem_98 h0 ha hj]

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs36

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs36
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096 aux_sym_5167.aux_sym_10058
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253)

namespace AuxNs1429

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

theorem aux_lem_31192 (g : aux_sym_2902 p m) (c : AuxNs265 p) (v : AuxNs5926 p) : sumDef_236 g (c • v) =
    c • sumDef_236 g v := by
  unfold sumDef_236
  rw [Finsupp.sum_smul_index (h := fun l x => x • auxDef_546 (g.1 (aux_sym_253 l))) fun _ => zero_smul _ _,
      Finsupp.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_smul _ _ _

theorem aux_lem_4424 (g : aux_sym_2902 p m) (hg : g.1 (aux_sym_253 0) = aux_sym_253 0) (k : ℕ) : aux_sym_192 g (aux_decl_292 (aux_sym_253 0) k) =
    aux_decl_292 (aux_sym_253 0) k := by
  rw [aux_eq_lem_5195, hg]

theorem aux_eq_lem_6706 (g : aux_sym_2902 p m) (hg : g.1 (aux_sym_253 0) = aux_sym_253 0) : aux_sym_192 g (aux_sym_251 (aux_sym_253 0 : aux_sym_7019 p m)) = aux_sym_251 (aux_sym_253 0) := by
  rw [aux_sym_251, aux_eq_lem_332, Set.image_singleton, hg]

theorem aux_lem_17912 {g : aux_sym_2902 p m} (hg : g.1 (aux_sym_253 0) = aux_sym_253 0) (hh : aux_sym_192 g (hyp 1 0) = hyp 1 0) {N : aux_sym_10453 p m}
    (h : AuxNs6004 1 0 N) : AuxNs6004 1 0 (aux_sym_192 g N) := by
  have aux_sym_864 := h.aux_sym_192 g
  have hyp_eq : hyp (g * 1) 0 = hyp 1 0 := by rw [← aux_eq_lem_875, hh]
  unfold AuxNs6004 at aux_sym_864 ⊢
  rw [hyp_eq] at aux_sym_864
  simp only [aux_sym_1256.aux_sym_53, mul_one, hg] at aux_sym_864
  exact aux_sym_864

variable {Ω : aux_sym_3844.{0} (aux_sym_7932 p)} {κ : ℝ} {X : AuxNs2134 m Ω κ}

theorem aux_eq_lem_3574 (g : aux_sym_2902 p m) {M : aux_sym_3844.{0} (aux_sym_7932 p)} {Φ : Ω.toAuxStruct26.Hom M.toAuxStruct26} (h : aux_sym_3844.AuxNs2400 Φ)
    (x : Ω.F) :
    aux_sym_2222 h (X.a g • x) = aux_sym_2222 ((X.act.aux_lem_29522 g).comp h) x :=
  aux_sym_6440.ext (funext fun _ => rfl)

theorem aux_lem_6533 {g : aux_sym_2902 p m} (hg : g.1 (aux_sym_253 0) = aux_sym_253 0) (hh : aux_sym_192 g (hyp 1 0) = hyp 1 0) {y : Ω.F}
    (hy : X.Over {N | AuxNs6004 1 0 N} y) : X.Over {N | AuxNs6004 1 0 N} (X.a g • y) := fun M Φ h n hn => by
  rw [aux_eq_lem_3574]
  refine hy M _ _ n fun N hN => ?_
  rw [← aux_eq_lem_3574, X.aux_eq_lem_3935 g (AuxNs6004.aux_sym_2611 hN)]
  exact hn _ (aux_lem_17912 hg hh hN)

end AuxNs1429

open AuxNs1429 in
theorem aux_lem_23251 : AuxNs1429 := by
  intro p _ m Ω κ X O g v j y aux_sym_6589 hg hh hy
  obtain ⟨aux_sym_1635, law⟩ := hy
  refine ⟨aux_lem_6533 hg hh aux_sym_1635, ?_⟩
  have off : ((p : AuxNs265 p) ^ (m + 1 - j) • v) 0 = 0 := by
    rw [Finsupp.smul_apply, aux_sym_6589, _root_.smul_zero]
  have aux_sym_10578 := X.aux_eq_lem_3935 g (.inl (aux_lem_21026 (aux_sym_253 0) (m + 1 - j)))
  have aux_sym_9445 := X.aux_eq_lem_3935 g (.inl (Submodule.fg_span_singleton (aux_sym_253 0 : aux_sym_7019 p m)))
  rw [aux_lem_4424 g hg] at aux_sym_10578
  rw [aux_eq_lem_6706 g hg] at aux_sym_9445
  rw [← aux_lem_31192, ← O.move g _ off hg hh, ← aux_sym_10578, ← aux_sym_9445, ← AuxNs723.aux_sym_7451, ← AuxNs723.aux_sym_7451,
      ← AuxNs723.aux_sym_7451, law]

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs36

end

end

section

open Filter
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs36
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096 aux_sym_5167.aux_sym_10058
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253)

variable {p : ℕ} [Fact p.Prime] {m : ℕ} {Ω : aux_sym_3844.{0} (aux_sym_7932 p)} {κ : ℝ} {X : AuxNs2134 m Ω κ}

private theorem aux_eq_lem_8734 (c s : AuxNs265 p) (v : AuxNs5926 p) (a : ℕ) :
    (c • v).update a (s * (c • v) a) = c • v.update a (s * v a) := by
  ext l
  rcases eq_or_ne l a with rfl | h
  · simp [mul_left_comm]
  · simp [Finsupp.update_apply, h]

private theorem aux_lem_20470 {a : ℕ} (ha : a ≠ 0) {N : aux_sym_10453 p m} (hN : N.FG) (h : N ≤ aux_sym_251 (aux_sym_253 0)) :
    (X.aux_sym_1545 a).AuxNs5301 (X.ζ N) := by
  have aux_sym_5556 := SubmoduleLinearMapNs7.finsupp_lem_19 (N := N) (N' := ⊥) (a := a)
    (h.trans (SubmoduleLinearMapNs7.aux_le_lem_1322 1 (Ne.symm ha))) bot_le 1
  rw [sup_bot_eq] at aux_sym_5556
  exact X.aux_lem_28082 (.inl hN) aux_sym_5556

private theorem aux_lem_16434 {a : ℕ} (ha : a ≠ 0) (D : ℕ) (r : (aux_sym_7932 p)ˣ) {y : Ω.F}
    (hy : X.Over {N | AuxNs6004 1 0 N} y) :
    X.Over {N | AuxNs6004 1 0 N} (auxDef_4375 ((X.aux_sym_1545 a).tor p D r) • y) := by
  refine AuxNs2134.Over.aux_sym_303 ?_ hy
  rw [AuxNs5727.aux_eq_lem_13575]
  refine AuxNs2134.AuxNs5588.aux_sym_262 ?_ ?_ _
  · rw [X.aux_eq_lem_13061]
    exact AuxNs2134.Over.zeta (SubmoduleLinearMapNs7.aux_lem_14172 ha).1
  · rw [X.aux_eq_lem_3632]
    exact AuxNs2134.Over.zeta (SubmoduleLinearMapNs7.aux_lem_14172 ha).2

theorem aux_lem_26317 : wittPrimeDef_6 := by
  intro lim cancel h_step_6794 p _ m Ω κ X O a t v j y ha aux_sym_10642 hj ⟨hy, aux_sym_3024⟩
  have hk : m + 1 - j ≤ m + 1 := Nat.sub_le _ _
  have h_step_51599 : ∀ D, auxDef_4375 ((X.aux_sym_1545 a).tor p D (auxDef_10369 D t)) • X.ζ (aux_decl_292 (aux_sym_253 0) (m + 1 - j)) =
      X.ζ (aux_decl_292 (aux_sym_253 0) (m + 1 - j)) := fun D =>
    AuxNs2871.aux_eq_lem_352 (aux_lem_20470 ha (aux_lem_21026 _ _) (SubmoduleLinearMapNs7.aux_le_lem_8723 _ _)) D _
  have aux_sym_6963 : ∀ D, auxDef_4375 ((X.aux_sym_1545 a).tor p D (auxDef_10369 D t)) • X.ζ (aux_sym_251 (aux_sym_253 0)) = X.ζ (aux_sym_251 (aux_sym_253 0)) :=
      fun D =>
    AuxNs2871.aux_eq_lem_352 (aux_lem_20470 ha (Submodule.fg_span_singleton _) le_rfl) D _
  have aux_sym_864 : ∀ D, (auxDef_4375 ((X.aux_sym_1545 a).tor p D (auxDef_10369 D t)) • y ⊞₂ X.ζ (aux_decl_292 (aux_sym_253 0) (m + 1 - j))) ⊞₂
      X.ζ (aux_sym_251 (aux_sym_253 0)) =
      auxDef_4375 ((X.aux_sym_1545 a).tor p D (auxDef_10369 D t)) • O.pt ((p : AuxNs265 p) ^ (m + 1 - j) • v) ⊞₂ X.ζ
          (aux_sym_251 (aux_sym_253 0)) := by
    intro D
    calc _ = auxDef_4375 ((X.aux_sym_1545 a).tor p D (auxDef_10369 D t)) •
          ((y ⊞₂ X.ζ (aux_decl_292 (aux_sym_253 0) (m + 1 - j))) ⊞₂ X.ζ (aux_sym_251 (aux_sym_253 0))) := by
          rw [AuxNs723.aux_sym_7451, AuxNs723.aux_sym_7451, h_step_51599, aux_sym_6963]
      _ = _ := by rw [aux_sym_3024, AuxNs723.aux_sym_7451, aux_sym_6963]
  have h0 : ((p : AuxNs265 p) ^ (m + 1 - j) • v) 0 = 0 := by simp [aux_sym_10642]
  obtain ⟨c, hc⟩ := O.aux_sym_2624 a t _ ha h0
  rw [aux_eq_lem_8734] at hc
  have aux_sym_8479 : ∀ᶠ D in atTop, aux_sym_7087 ((auxDef_4375 ((X.aux_sym_1545 a).tor p D (auxDef_10369 D t)) • y ⊞₂ X.ζ
      (aux_decl_292 (aux_sym_253 0) (m + 1 - j))) ⊞₂
      X.ζ (aux_sym_251 (aux_sym_253 0))) (O.pt ((p : AuxNs265 p) ^ (m + 1 - j) • v.update a
          (WittVector.teichmuller p (t : aux_sym_7932 p) * v a)) ⊞₂
      X.ζ (aux_sym_251 (aux_sym_253 0))) (|c| / (p : ℝ) ^ D) := hc.mono fun D hD => by
    rw [aux_sym_864]
    refine (hD.box (aux_sym_7087.aux_sym_169 _ le_rfl)).mono ?_
    rw [add_zero]
    exact div_le_div_of_nonneg_right (le_abs_self c) (pow_nonneg (Nat.cast_nonneg p) D)
  obtain ⟨D₀, h_step_19176⟩ := eventually_atTop.1 aux_sym_8479
  have aux_sym_3169 : ∃ c : ℝ, ∀ᶠ D in atTop, ∀ D' ≥ D,
      aux_sym_7087 (auxDef_4375 ((X.aux_sym_1545 a).tor p D (auxDef_10369 D t)) • y)
      (auxDef_4375 ((X.aux_sym_1545 a).tor p D' (auxDef_10369 D' t)) • y) (c / (p : ℝ) ^ D) := by
    refine ⟨2 * |c|, eventually_atTop.2 ⟨D₀, fun D hD D' hD' => ?_⟩⟩
    refine cancel p m Ω κ X _ _ (m + 1 - j) _ hk (aux_lem_16434 ha D _ hy) (aux_lem_16434 ha D' _ hy) ?_
    refine ((h_step_19176 D hD).trans (h_step_19176 D' (hD.trans hD')).symm).mono ?_
    have one : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
    have le : |c| / (p : ℝ) ^ D' ≤ |c| / (p : ℝ) ^ D :=
      div_le_div_of_nonneg_left (abs_nonneg c) (pow_pos (by linarith) D) (pow_le_pow_right₀ one hD')
    rw [mul_div_assoc]
    linarith
  obtain ⟨y', hy'⟩ := (lim p Ω _).1 aux_sym_3169
  refine ⟨y', ⟨h_step_6794 p m Ω κ X _ _ y' (fun D => aux_lem_16434 ha D _ hy) hy', ?_⟩, hy'⟩
  obtain ⟨c', hc'⟩ := hy'
  refine (lim p Ω _).2.1 _ _ ⟨c', hc'.mono fun D hD => ?_⟩ ⟨|c|, aux_sym_8479⟩
  simpa using (hD.box (aux_sym_7087.aux_sym_169 (X.ζ (aux_decl_292 (aux_sym_253 0) (m + 1 - j))) le_rfl)).box
      (aux_sym_7087.aux_sym_169 (X.ζ (aux_sym_251 (aux_sym_253 0))) le_rfl)

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs36

end

end

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs36
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096 aux_sym_5167.aux_sym_10058
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253)

namespace AuxNs5778

variable {p m : ℕ}

theorem aux_eq_lem_9919 {g : aux_sym_2902 p m} {i : ℕ} {a : aux_sym_7019 p m} (h0 : a 0 = 0) (hi : a i = 0)
    (hg : auxDef_2442 g i) :
    g.1 a = a := by
  conv_lhs => rw [← Finsupp.sum_single a]
  rw [map_finsuppSum]
  conv_rhs => rw [← Finsupp.sum_single a]
  refine Finsupp.sum_congr fun l hl => ?_
  have h_step_17229 : l ≠ 0 := fun e => Finsupp.mem_support_iff.1 hl (e ▸ h0)
  have hli : l ≠ i := fun e => Finsupp.mem_support_iff.1 hl (e ▸ hi)
  have hs : Finsupp.single l (a l) = a l • aux_sym_253 (p := p) (j := m) l := by simp [aux_sym_253]
  rw [hs, map_smul, hg l, Equiv.swap_apply_of_ne_of_ne h_step_17229 hli]

theorem aux_eq_lem_5195 {g : aux_sym_2902 p m} {i : ℕ} {a : aux_sym_7019 p m} (h0 : a 0 = 0) (hi : a i = 0) (hg : auxDef_2442 g i)
    (j : ℕ) :
    aux_sym_192 g (aux_decl_292 a j) = aux_decl_292 a j := by
  rw [aux_sym_192, aux_decl_292, Submodule.map_span, Set.image_singleton, LinearEquiv.coe_coe, map_smul,
      aux_eq_lem_9919 h0 hi hg]

end AuxNs5778

theorem aux_lem_10333 : AuxNs5778 := by
  intro p _ m Ω κ X g i a j h0 hi hg
  rw [X.aux_eq_lem_3935 g (Or.inl (aux_lem_21026 a j)), AuxNs5778.aux_eq_lem_5195 h0 hi hg]

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs36

end

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs36
open aux_sym_4249 aux_sym_4249.AuxNs4096
open aux_sym_4249.aux_sym_1256 (aux_sym_7019 aux_sym_2902 aux_sym_253)

variable {p m : ℕ}

private lemma aux_mem_lem_1908 {k l : ℕ} (aux_sym_8910 : k ≠ l) : (aux_sym_253 k : aux_sym_7019 p m) ∈ hyp (1 : aux_sym_2902 p m) l :=
  Submodule.subset_span ⟨k, Set.mem_compl_singleton_iff.2 aux_sym_8910, rfl⟩

private lemma aux_eq_zero_lem_1489 {l : ℕ} {x : aux_sym_7019 p m} (hx : x ∈ hyp (1 : aux_sym_2902 p m) l) :
    x l = 0 := by
  have hle : hyp (1 : aux_sym_2902 p m) l ≤ LinearMap.ker (Finsupp.lapply l) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨k, hk, rfl⟩
    have aux_sym_8910 : k ≠ l := Set.mem_compl_singleton_iff.1 hk
    simp [aux_sym_4249.aux_sym_1256.aux_sym_53, aux_sym_253, aux_sym_8910]
  simpa using hle hx

private lemma finsupp_eq_of_zmod_lem_3 {s : aux_sym_2902 p m} {i : ℕ} (hs : auxDef_2442 s i) (k : ℕ)
    (c : ZMod (p ^ (m + 1))) :
    s.1 (Finsupp.single k c) = Finsupp.single (Equiv.swap 0 i k) c := by
  have hk : (Finsupp.single k c : aux_sym_7019 p m) = c • aux_sym_253 k := by simp [aux_sym_253]
  rw [hk, map_smul, hs k]
  simp [aux_sym_253]

private lemma aux_eq_lem_6312 {s : aux_sym_2902 p m} {i : ℕ} (hs : auxDef_2442 s i) {x : aux_sym_7019 p m}
    (h0 : x 0 = 0)
    (hi : x i = 0) : s.1 x = x := by
  conv_lhs => rw [← Finsupp.sum_single x]
  rw [Finsupp.sum, map_sum]
  conv_rhs => rw [← Finsupp.sum_single x]
  refine Finset.sum_congr rfl fun k hk => ?_
  have aux_sym_6142 : k ≠ 0 := by rintro rfl; exact (Finsupp.mem_support_iff.1 hk) h0
  have hki : k ≠ i := by rintro rfl; exact (Finsupp.mem_support_iff.1 hk) hi
  rw [finsupp_eq_of_zmod_lem_3 hs, Equiv.swap_apply_of_ne_of_ne aux_sym_6142 hki]

private lemma aux_eq_lem_9096 {g s : aux_sym_2902 p m} {i : ℕ} (hs : auxDef_2442 s i) (hg0 : g.1 (aux_sym_253 0) = aux_sym_253 0)
    (hgi : g.1 (aux_sym_253 i) = aux_sym_253 i) (aux_sym_8602 : aux_sym_192 g (hyp 1 0) = hyp 1 0) (hhi : aux_sym_192 g (hyp 1 i) = hyp 1 i)
    (k : ℕ) :
    s.1 (g.1 (aux_sym_253 k)) = g.1 (s.1 (aux_sym_253 k)) := by
  by_cases aux_sym_6142 : k = 0
  · subst aux_sym_6142
    rw [hg0, hs 0, Equiv.swap_apply_left, hgi]
  by_cases hki : k = i
  · subst hki
    rw [hgi, hs k, Equiv.swap_apply_right, hg0]
  have h_step_55783 : g.1 (aux_sym_253 k) ∈ hyp (1 : aux_sym_2902 p m) 0 := by
    rw [← aux_sym_8602]; exact Submodule.mem_map_of_mem (aux_mem_lem_1908 aux_sym_6142)
  have h_step_19334 : g.1 (aux_sym_253 k) ∈ hyp (1 : aux_sym_2902 p m) i := by
    rw [← hhi]; exact Submodule.mem_map_of_mem (aux_mem_lem_1908 hki)
  rw [aux_eq_lem_6312 hs (aux_eq_zero_lem_1489 h_step_55783)
      (aux_eq_zero_lem_1489 h_step_19334), hs k,
    Equiv.swap_apply_of_ne_of_ne aux_sym_6142 hki]

theorem aux_lem_16045 : primeDef_5 := by
  intro p _ m g s i hs hg0 hgi aux_sym_8602 hhi
  refine Subtype.ext (LinearEquiv.toLinearMap_injective (Finsupp.lhom_ext fun k c => ?_))
  have hk : (Finsupp.single k c : aux_sym_7019 p m) = c • aux_sym_253 k := by simp [aux_sym_253]
  simp only [Subgroup.coe_mul, LinearEquiv.coe_toLinearMap, LinearEquiv.mul_apply, hk, map_smul]
  rw [aux_eq_lem_9096 hs hg0 hgi aux_sym_8602 hhi k]

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs36

end

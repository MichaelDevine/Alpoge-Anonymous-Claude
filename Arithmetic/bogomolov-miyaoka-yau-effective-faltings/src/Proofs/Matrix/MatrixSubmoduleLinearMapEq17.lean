import Proofs.Derivation.DerivationMatrixDet34
import Proofs.Finsupp.FinsuppMod
import Proofs.Finrank.FinrankNnrealFinsetEq
import Proofs.Valuation.ValuationAlgHomNnreal4
import Proofs.Valuation.ValuationAlgHomNnrealNeZero

namespace aux_sym_5167.AuxNs6291.AuxNs105

open Module AuxNs253
open scoped Classical NNReal

set_option linter.unusedVariables false

theorem aux_eq_lem_7308 (cl : AuxNs2638) (co : algHomDef_52) {L : Type} [Field L] {S : AuxNs5357 L} {z : ∀ β : S.aux_sym_10325, S.K β.1}
    (hz : ∀ β : S.aux_sym_10325, β.2.aux_sym_61 (z β) = 1) {β : S.aux_sym_10325} {e : ℕ → S.K β.1} (he : aux_sym_7951 (S.X β.1) 1 β.2 (z β) e) (j : ℕ)
    (γ : S.aux_sym_10325) (i : ℕ) : auxDef_5497 S 1 z γ (aux_sym_6568 i) (Pi.single β.1 (e (j + 1))) = if β = γ ∧ j + 1 = i then 1 else 0 := by
  obtain ⟨a, P⟩ := β
  obtain ⟨a', Q⟩ := γ
  by_cases h : a = a'
  · subst h
    simpa [auxDef_5497] using aux_eq_lem_3523 (S.X a) cl co (z := fun P => z ⟨a, P⟩) (fun P => hz ⟨a, P⟩) he j Q i
  · rw [auxDef_5497, Pi.single_eq_of_ne (Ne.symm h), if_neg fun c => h (congrArg Sigma.fst c.1), ← aux_eq_lem_6843 _ co (hz _),
      map_zero]

theorem aux_mem_lem_1424 (cl : AuxNs2638) (aux_sym_2765 : AuxNs5595) {L : Type} [Field L] {S : AuxNs5357 L} {E : ∀ i, AuxNs84 L (S.K i)}
    (hE : ∀ β ∈ S.aux_decl_114, E β.1 β.2 = 0) {f : ∀ i, S.K i} (hf : ∀ i, f i ∈ (S.X i).R 1 (E i)) : f ∈ S.aux_sym_4509 1 E := by
  obtain ⟨-, aux_sym_1945, ge, -⟩ := aux_sym_2765.skel L S
  refine Submodule.subset_span ⟨fun i => aux_lem_22936 _ cl 1 (fun P => ?_) (hf i), fun β hβ => ?_⟩
  · rw [Finsupp.add_apply, one_smul, aux_sym_1945]
    split_ifs <;> omega
  · have a : ∀ γ ∈ S.aux_decl_114, γ.2.val (f γ.1 * S.gen γ ^ (1 : ℤ)) = 0 := fun γ hγ => by
      have : γ.2.aux_decl_218 1 (f γ.1 * S.gen γ) := γ.2.aux_lem_27824 (by rw [aux_sym_1945, if_pos hγ, hE γ hγ]; omega)
        (γ.2.aux_sym_1014 cl.aux_sym_7194 ((aux_iff_lem_444 cl).1 (hf _) γ.2) (Or.inr (ge γ).2.ge))
      rw [zpow_one, (γ.2.aux_iff_lem_8 cl (γ.2.aux_lem_27824 zero_le_one this)).2 this]
    rw [a β hβ, a _ (S.aux_sym_1375.2 hβ), mul_zero]

theorem sum_eq_of_finset_lem_17 (fl : matrixTraceSubmoduleDef_3) (aux_sym_3452 : finsetSumDef_20) (cc : auxDef_266) (wi : AuxNs265) (cl : AuxNs2638) (aux_sym_2765 : AuxNs5595)
    (co : algHomDef_52) (la : derivationDef_52) (aux_sym_4032 : auxDef_11051) (aux_sym_9323 : auxDef_1621) (sg : finsetDef_46) {L ι : Type} [Field L] (S : AuxNs5357 L)
    {f : ∀ i, S.K i} {π : ι → S.aux_sym_10325} {D : Finset ι} {z : ∀ β : S.aux_sym_10325, S.K β.1} {N : ℕ} (hD : finsetDef_255 S π D)
    (hp : finsetDef_30 S f π D z N) : ∃ σ : L, ∀ n ≥ (1 : ℤ), ∀ (e : ι → ℕ → ∀ i, S.K i) (r : ℕ) (q : Fin r → ∀ i, S.K i) τ,
      submoduleLinIndepDef L q (S.aux_sym_4509 n 0) → ((∀ x ∈ D, finsuppDef_40 S n (π x) z (e x)) ∨ n = 1 ∧ ∀ x ∈ D, ∀ j β i,
        auxDef_5497 S 1 z β (aux_sym_6568 i) (e x (j + 1)) = if π x = β ∧ j + 1 = i then 1 else 0) → finsetDef_237 S n f π D z N e q τ →
      2 * τ = (auxDef_1844 n : L) * σ + ((n * (n - 1) : ℤ) : L) * ∑ β ∈ S.aux_decl_114, aux_sym_10202 S f z β := by
  have := (S.aux_sym_5632 S.pos.some).fld_2218
  let α : (∀ i, S.K i) → S.aux_sym_10325 → ℤ → L := fun g β i => β.2.aux_decl_4 (z β) i (g β.1 * (S.X β.1).D (z β))
  let x : ∀ i, S.K i := fun i => (S.X i).x
  refine ⟨(aux_sym_7843 (α 1) (α (x * f)) + aux_sym_7843 (α f) (α x)) / 6, fun n hn e r q τ hq he hτ => ?_⟩
  obtain ⟨Y, hY, hG, ap, hT⟩ := aux_sym_9323 L S n z fun β => (hp β).1
  choose T hT aux_sym_4960 using hT
  have sp : T f + T f = T 1 * T (x * f) - T (x * f) * T 1 + (T f * T x - T x * T f) :=
    LinearMap.ext fun g => funext fun i => by simpa [hT, auxDef_10302] using LinearMapNnrealNs.split la (S.X i) n (f i) (g i)
  have aux_sym_5344 := fun β => ((co L _ (S.X _) β.2 _ (hp β).1).2.2.2.2.1 _ _).1 (hp β).2
  have ta : matrixTraceFinsetDef (fun x i => Y.c (π x) i) (T f) n (fun x => α f (π x) 1) D N e q τ := by
    convert hτ using 1
    simp only [finsetDef_237, matrixTraceFinsetDef, hY, hT, aux_sym_10202, α]
  rcases he with he | ⟨rfl, he⟩
  · obtain ⟨Γ, aux_sym_8265⟩ := sg L ι S n z Y π D e r q hn hY hG ap hD he hq
    have := aux_sym_4032 L _ _ _ Y n _ Γ π D e r q _ _ _ _ _ _ _ _ N τ aux_sym_8265 (aux_sym_4960 f) (aux_sym_4960 1) (aux_sym_4960 x) (aux_sym_4960 (x * f)) sp
      (fun β i hi => aux_sym_5344 β i (by convert hi)) ta
    simp only [aux_sym_10202]
    push_cast at this ⊢
    linear_combination this / 6
  have aux_sym_9551 : ∀ β g (j : ℕ), (∀ γ i, auxDef_5497 S 1 z γ (aux_sym_6568 i) g = if β = γ ∧ j + 1 = i then 1 else 0) →
      Y.aux_sym_5331 g = Finsupp.single (β, j + 1) 1 := fun β g j h =>
    Finsupp.ext fun y => by simp [aux_sym_10109.aux_eq_lem_10422, hY, h, Finsupp.single_apply, Prod.ext_iff]
  have := eq_of_finset_lem_60 fl aux_sym_3452 cc wi ⟨hD.1, hq.1, fun g hg => hq.2.ge (aux_mem_lem_1424 cl aux_sym_2765 (by simp) fun i =>
      (aux_iff_lem_444 cl).2 fun P => (hG ⟨i, P⟩ 0 g).1 fun l hl => by
        rw [← show aux_sym_6568 (-l - 1).toNat = l by rw [aux_sym_6568]; omega]
        exact DFunLike.congr_fun hg (_, _)), fun i β j => ?_,
    fun β j => (aux_exists_lem_423 _ cl co (hp β).1).elim fun e he => ⟨_, aux_sym_9551 β _ j (aux_eq_lem_7308 cl co (fun β => (hp β).1) he j)⟩,
    fun x hx j => aux_sym_9551 _ _ j (he x hx j), fun v => ?_⟩ (aux_sym_4960 f) (aux_sym_4960 1) (aux_sym_4960 x) (aux_sym_4960 (x * f)) sp
    (fun β i hi => aux_sym_5344 β i (by
      by_cases c : β ∈ D.image π
      · simpa [c] using (by convert hi : i < if β ∈ D.image π then 1 - (N : ℤ) else 0)
      · have : i < 0 := by simpa [c] using (by convert hi : i < if β ∈ D.image π then 1 - (N : ℤ) else 0)
        rw [if_neg c]
        split_ifs <;> omega)) ta
  · rw [show auxDef_1844 1 = 1 from rfl]
    push_cast
    linear_combination this / 6
  · refine (hG β _ _).2 ((aux_iff_lem_444 cl).1 ((((aux_sym_2765.skel L S).2.2.2.2.2.1 1 0 _ (by simp)).1
      (hq.2.le (Submodule.subset_span ⟨i, rfl⟩))).1 β.1) β.2) _ ?_
    simp only [Pi.zero_apply, add_zero, one_smul, (aux_sym_2765.skel L S).2.1, aux_sym_6568]
    split_ifs <;> omega
  · have : ∀ i, ∃ P, (⟨i, P⟩ : S.aux_sym_10325) ∈ D.image π := fun i => by
      obtain ⟨x, hx, rfl⟩ := hD.2.2 i
      exact ⟨(π x).2, Finset.mem_image_of_mem _ hx⟩
    choose Q hQ using this
    exact (ap Q v).imp fun g hg y hy => hg y fun h => hy (by convert hQ y.1.1)

theorem aux_lem_1295 (cl : AuxNs2638) (co : algHomDef_52) {k F : Type} [Field k] [Field F] [Algebra k F] [AuxNs699 k F]
    {X : Frame k F} {x : aux_sym_9762 k F} {z q : F} {m : ℤ} (hz : x.aux_sym_61 z = 1) (hq : q ∈ X.R 1 (Finsupp.single x m)) :
    aux_decl_138 X 1 z x (aux_sym_6568 0) q = 0 := by
  obtain ⟨T, h1, h2⟩ := cl.fld_1305 k F X q
  rw [Finset.sum_eq_single x (fun P _ h => cl.fld_2770 k F X P q (by
    simpa [Finsupp.single_eq_of_ne h] using (aux_iff_lem_444 cl).1 hq P)) (h1 x), (co k F X x z hz).2.2.2.2.2.2.2.2.2] at h2
  rwa [aux_decl_138, zpow_one]

theorem aux_lem_23691 (cl : AuxNs2638) (aux_sym_2765 : AuxNs5595) (aux_sym_6762 : AuxNs5246) (co : algHomDef_52) (rc : auxDef_697) (aux_sym_4565 : finsuppDef_21) :
    valuationNnrealDef_11 fun L Ω F _ _ _ _ _ _ X b S M => ∀ x, M.sp x ∉ S.aux_decl_114 →
      (∀ y ∈ S.aux_sym_4509 1 0, ∃ q ∈ X.R 1 0, aux_sym_5384 X 1 b q ≤ 1 ∧ M.aux_sym_8801 X 1 q = y) ∧
      ∃ e, aux_sym_7951 X 1 x (aux_sym_5619 M x) e ∧ (∀ j i, M.aux_sym_4658 X 1 i (e j) ≤ 1) ∧ ∀ j β i,
        auxDef_5497 S 1 (auxDef_12100 M) β (aux_sym_6568 i) (M.aux_sym_8801 X 1 (e (j + 1))) = if M.sp x = β ∧ j + 1 = i then 1 else 0 := by
  intro L Ω F _ _ _ _ _ _ t ht hg X b S M hM x hx
  obtain ⟨aux_sym_7014, -, -, -, -, aux_sym_3679⟩ := rc L Ω F t ht hg X b S M hM x hx
  have on := aux_sym_4565 L Ω F t ht hg X b S M hM x hx
  refine ⟨fun y hy => ?_, ?_⟩
  · have le : S.aux_sym_4509 1 0 ≤ S.aux_sym_4509 1 (M.push (Finsupp.single x 1)) := Submodule.span_mono fun f hf =>
      ⟨fun i => aux_lem_22936 _ cl 1 (fun P => by
        rw [Finsupp.add_apply, Finsupp.add_apply, finsupp_eq_lem_178, aux_eq_lem_1627 _ ⟨i, P⟩]
        split_ifs <;> simp) (hf.1 i), hf.2⟩
    obtain ⟨q, hq, aux_sym_6589, rfl⟩ := on 1 le_rfl y (le hy)
    have hq' : q ∈ X.R 1 0 := (aux_iff_lem_444 cl).2 fun P => by
      by_cases c : P = x
      · subst c
        refine (aux_iff_lem_1283 X co aux_sym_7014 1 0 q).2 fun l hl => (lt_or_eq_of_le (show l ≤ aux_sym_6568 0 by rw [aux_sym_6568]; omega)).elim
          (fun h => (aux_iff_lem_1283 X co aux_sym_7014 1 _ q).1 ((aux_iff_lem_444 cl).1 hq P) l (by simpa [aux_sym_6568] using h))
          fun h => h ▸ aux_lem_1295 cl co aux_sym_7014 hq
      · simpa [Finsupp.single_eq_of_ne c] using (aux_iff_lem_444 cl).1 hq P
    exact ⟨q, hq', (aux_lem_17857 hM aux_sym_6762 ht hg le_rfl hq' 1).2 aux_sym_6589, rfl⟩
  obtain ⟨y, hy⟩ := aux_exists_lem_423 (S.X _) cl co (hM.par (M.sp x)).2.1
  have sp := aux_eq_lem_7308 cl co (z := auxDef_12100 M) (fun β => (hM.par β).2.1) hy
  have ex : ∀ j : ℕ, ∃ q, q ∈ X.R 1 (Finsupp.single x (((j + 1 : ℕ) : ℤ) + 1)) ∧
      (∀ i, M.aux_sym_4658 X 1 i q ≤ 1 ∧ M.aux_sym_8801 X 1 q i = (Pi.single (M.sp x).1 (y (j + 1)) : ∀ i, S.K i) i) ∧
      ∀ i, aux_decl_138 X 1 (aux_sym_5619 M x) x (aux_sym_6568 i) q = if i = j + 1 then 1 else 0 := fun j => by
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    choose! e e1 e2 aux_sym_7858 using ih
    obtain ⟨q, hq, aux_sym_6589, hr⟩ := on (((j + 1 : ℕ) : ℤ) + 1) (by omega) (Pi.single (M.sp x).1 (y (j + 1))) (by
      rw [finsupp_eq_lem_178]
      refine aux_mem_lem_1424 cl aux_sym_2765 (fun β hβ => by rw [aux_eq_lem_1627, if_neg fun c : M.sp x = β => hx (c ▸ hβ)]) fun i => ?_
      by_cases c : i = (M.sp x).1
      · subst c
        simpa using (hy (j + 1)).1
      · simp [Pi.single_eq_of_ne c])
    have aux_sym_10648 := fun i => aux_sym_3679 1 q (aux_sym_6589 _) (fun y hy _ => by
      simpa [Finsupp.single_eq_of_ne hy] using (aux_iff_lem_444 cl).1 hq y) (aux_sym_6568 i)
    simp only [hr, sp, true_and] at aux_sym_10648
    have n1 : aux_sym_7087 b.1 (aux_decl_138 X 1 (aux_sym_5619 M x) x (aux_sym_6568 (j + 1)) q)⁻¹ (1 : L) := by
      simpa [aux_sym_7087] using AuxNs270.lt_of_valuation_nnreal_lem_2 b.1 (by simpa [aux_sym_7087] using aux_sym_10648 (j + 1))
    have c0 : aux_decl_138 X 1 (aux_sym_5619 M x) x (aux_sym_6568 (j + 1)) q ≠ 0 := fun h => by simp [aux_sym_7087, h] at n1
    refine ⟨(aux_decl_138 X 1 (aux_sym_5619 M x) x (aux_sym_6568 (j + 1)) q)⁻¹ • (q - ∑ l ∈ Finset.range j, aux_decl_138 X 1 (aux_sym_5619 M x) x (aux_sym_6568 (l + 1)) q • e l),
      Submodule.smul_mem _ _ (sub_mem hq (Submodule.sum_mem _ fun l hl => Submodule.smul_mem _ _
        (aux_lem_22936 X cl 1 (Finsupp.single_le_single.2 ?_) (e1 l (by simpa using hl))))), fun i => ?_, fun i => ?_⟩
    · have := Finset.mem_range.1 hl
      omega
    · have a1 := sum_le_of_finset_lem_56 hM (Finset.range j) (g := fun _ => 0) fun l hl => by
        simpa [(Finset.mem_range.1 hl).ne'] using aux_le_lem_8189 hM (aux_sym_10648 (l + 1)) (e2 l (by simpa using hl) i).1
      have a2 := aux_le_lem_9956 hM (aux_sym_6589 i) a1.1
      simpa [a2.2, a1.2, hr] using aux_le_lem_8189 hM n1 a2.1
    · rw [← aux_eq_lem_6843 X co aux_sym_7014 1 (aux_sym_6568 i), map_smul, map_sub, map_sum, Finset.sum_congr rfl fun l hl => by
        rw [map_smul, aux_eq_lem_6843, aux_sym_7858 l (by simpa using hl)], aux_eq_lem_6843]
      rcases i with _ | i
      · simp [aux_lem_1295 cl co aux_sym_7014 hq]
      simp only [smul_eq_mul, mul_ite, mul_one, mul_zero, add_left_inj, Finset.sum_ite_eq, Finset.mem_range]
      rcases lt_trichotomy i j with h | rfl | h
      · simp [h, h.ne]
      · simp [c0]
      · rw [if_neg h.not_gt, if_neg h.ne', sub_zero,
          (aux_iff_lem_1283 X co aux_sym_7014 1 _ q).1 ((aux_iff_lem_444 cl).1 hq x) (aux_sym_6568 (i + 1)) (by rw [Finsupp.single_eq_same, aux_sym_6568]; omega),
          mul_zero]
  choose e e1 e2 aux_sym_7858 using ex
  refine ⟨fun j => j.casesOn 0 e, ?_, ?_, fun j β i => ?_⟩
  · rintro (_ | j)
    exacts [⟨zero_mem _, Or.inl ⟨rfl, rfl, rfl⟩⟩, ⟨e1 j, Or.inr (aux_sym_7858 j)⟩]
  · rintro (_ | j) i
    exacts [by simp [AuxStruct121.aux_sym_4658], (e2 j i).1]
  · rw [← sp, ← show M.aux_sym_8801 X 1 (e j) = _ from funext fun i => (e2 j i).2]

def auxDef_3975 : Prop := valuationNnrealDef_11 fun L Ω F _ _ _ _ _ _ X b S M => ∀ d a D N, Integral M b d a D N → Flat L b d →
  ∀ n ≥ (1 : ℤ), ∀ (e : aux_sym_9762 Ω F → ℕ → F) (r : ℕ) (q : Fin r → F) τ, (∀ j, q j ∈ X.R n 0) →
    AuxNs3290 b (aux_sym_5384 X n b) q → (∀ x ∈ D, aux_sym_7951 X n x (aux_sym_5619 M x) (e x) ∧ ∀ j i, M.aux_sym_4658 X n i (e x j) ≤ 1) →
    derivationFinsetDef_7 X n a D (aux_sym_5619 M) N e q τ → ∃ l, aux_sym_7087 b τ l ∧
      finsetDef_237 S n (derivationDef_133 M a) M.sp D (auxDef_12100 M) N (fun x j => M.aux_sym_8801 X n (e x j)) (fun j => M.aux_sym_8801 X n (q j)) l

theorem aux_lem_18359 : AuxNs2638 → AuxNs5246 → algHomDef_52 → derivationDef_15 → auxDef_2777 → auxDef_697 → auxDef_13262 → auxDef_14070 → auxDef_3975 := by
  intro cl aux_sym_6762 co lo aux_sym_1168 rc aux_sym_3555 aux_sym_8801 L Ω F _ _ _ _ _ _ t ht hg X b S M hM d a D N hI hf n hn e r q τ hq hon he ⟨m, hm, hτ⟩
  have aux_sym_1508 := fun i => (aux_sym_3555 L Ω F t ht hg X b S M hM d a i hI.log hf hI.lift (hI.size i)).2 n
  have aux_sym_2212 : ∀ j i, M.aux_sym_4658 X n i (q j) ≤ 1 := fun j => (aux_lem_17857 hM aux_sym_6762 ht hg hn (hq j) 1).1 ((aux_lem_31098 hon).1 j).le
  have aux_sym_3679 : ∀ x ∈ D, ∀ h, (∀ i, M.aux_sym_4658 X n i h ≤ 1) → (∀ y ∉ D, y.aux_decl_218 (-(n * X.K y)) h) → ∀ j,
      aux_sym_7087 b.1 (aux_decl_138 X n (aux_sym_5619 M x) x j (aux_decl_27 X n a h))
        (auxDef_5497 S n (auxDef_12100 M) (M.sp x) j (auxDef_10302 S n (derivationDef_133 M a) (M.aux_sym_8801 X n h))) := fun x hx h aux_sym_6589 hr j => by
    rw [← show M.aux_sym_8801 X n (aux_decl_27 X n a h) = _ from funext fun i => (aux_sym_1508 i h (aux_sym_6589 i)).2]
    refine (rc L Ω F t ht hg X b S M hM x (hI.marks.2.1 x hx)).2.2.2.2.2 n _ (aux_sym_1508 _ h (aux_sym_6589 _)).1 (fun y hy e => ?_) j
    have h_step_27721 : y ∉ D := fun h_step_27721 => hy (hI.marks.1 h_step_27721 hx e)
    exact (((lo Ω F X d a hI.lift).2 y _ (y.aux_eq_lem_12895 cl.fld_1474)).2.1 (hI.aux_sym_889.2 y h_step_27721) h).2 n (hr y h_step_27721)
  have aux_sym_8639 := fun x hx j => aux_sym_3679 x hx (q j) (aux_sym_2212 j) fun y _ => by simpa using (aux_iff_lem_444 cl).1 (hq j) y
  have tail := fun j i => sum_le_of_finset_lem_56 hM (n := n) (i := i) D fun x hx => sum_le_of_finset_lem_56 hM (Finset.range N) fun l _ =>
    aux_le_lem_8189 hM (aux_sym_8639 x hx j (aux_sym_6568 l)) ((he x hx).2 l i)
  have aux_sym_3 : ∀ j j', ∃ l : L, aux_sym_7087 b.1 (m j j') l := fun j j' => by
    refine ((aux_sym_1168 L Ω F t ht hg X b S M hM).1 _).1 (((aux_lem_31098 hon).2 (m j) j').trans ?_)
    rw [aux_lem_17857 hM aux_sym_6762 ht hg hn (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (hq l)),
      ← sub_eq_iff_eq_add.2 (hm j)]
    exact fun i => (aux_le_lem_9956 hM (aux_sym_1508 i _ (aux_sym_2212 j i)).1 (tail j i).1).1
  choose m' hm' using aux_sym_3
  refine ⟨_, ?_, Matrix.of m', fun j => funext fun i => ?_, rfl⟩
  · rw [hτ]
    refine (sum_mem_of_finset_lem_57 _ fun j _ => hm' j j).add (sum_mem_of_finset_lem_57 _ fun x hx => sum_mem_of_finset_lem_57 _ fun j _ =>
      (aux_sym_3679 x hx _ ((he x hx).2 j) (fun y hy => ?_) _).aux_sym_60
        (((aux_sym_8801 L Ω F t ht hg X b S M hM d a D N hI hf).2.1 x hx).mul (aux_lem_26779 _)))
    have aux_sym_8036 : y ≠ x := fun h => hy (h ▸ hx)
    simpa [Finsupp.single_eq_of_ne aux_sym_8036] using (aux_iff_lem_444 cl).1 ((he x hx).1 j).1 y
  · have hd := sum_le_of_finset_lem_56 hM (n := n) (i := i) Finset.univ fun l _ => aux_le_lem_8189 hM (hm' j l) (aux_sym_2212 l i)
    have := (aux_le_lem_7954 hM hd.1 (tail j i).1).2
    rw [hd.2, (tail j i).2, ← hm j, (aux_sym_1508 i _ (aux_sym_2212 j i)).2] at this
    simpa [Finset.sum_apply] using this

theorem submodule_le_lem_11 (aux_sym_6762 : AuxNs5246) (aux_sym_1168 : auxDef_2777) : valuationNnrealDef_11 fun L Ω F _ _ _ _ _ _ X b S M => ∀ n ≥ (1 : ℤ),
    (∀ y ∈ S.aux_sym_4509 n 0, ∃ q ∈ X.R n 0, aux_sym_5384 X n b q ≤ 1 ∧ M.aux_sym_8801 X n q = y) → ∀ (r : ℕ) (q : Fin r → F),
    Submodule.span Ω (Set.range q) = X.R n 0 → AuxNs3290 b (aux_sym_5384 X n b) q →
      submoduleLinIndepDef L (fun j => M.aux_sym_8801 X n (q j)) (S.aux_sym_4509 n 0) := by
  intro L Ω F _ _ _ _ _ _ t ht hg X b S M hM n hn on r q hq hon
  have aux_sym_7848 : ∀ j, q j ∈ X.R n 0 := fun j => hq ▸ Submodule.subset_span ⟨j, rfl⟩
  have aux_sym_2212 : ∀ j i, M.aux_sym_4658 X n i (q j) ≤ 1 := fun j =>
    (aux_lem_17857 hM aux_sym_6762 ht hg (by omega) (aux_sym_7848 j) 1).1 ((aux_lem_31098 hon).1 j).le
  have comb : ∀ (c : Fin r → Ω) (l : Fin r → L), (∀ j, aux_sym_7087 b.1 (c j) (l j)) → ∀ i, _ := fun c l h i =>
    sum_le_of_finset_lem_56 hM (n := n) (i := i) Finset.univ fun j _ => aux_le_lem_8189 hM (h j) (aux_sym_2212 j i)
  refine ⟨Fintype.linearIndependent_iff.2 fun l hl j => ?_, le_antisymm (Submodule.span_le.2 ?_) fun y hy => ?_⟩
  · refine (aux_sym_9106 (b := b) (l j)).aux_lem_392 ?_
    rw [aux_sym_7087, map_zero, sub_zero]
    refine ((aux_lem_31098 hon).2 (fun j => algebraMap L Ω (l j)) j).trans_lt ?_
    rw [(aux_sym_6762 L Ω F t ht hg X b S M hM).2.2.2.1 n (by omega) _
      (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (aux_sym_7848 l)), Finset.sup_lt_iff (by simp)]
    intro i _
    obtain ⟨h1, h2⟩ := comb _ l (fun j => aux_sym_9106 _) i
    exact (hM.aux_sym_2057 i _ h1).1 (h2.trans (by simpa [Finset.sum_apply] using congrFun hl i))
  · rintro _ ⟨j, rfl⟩
    simpa [aux_eq_zero_lem_553] using ((aux_sym_6762 L Ω F t ht hg X b S M hM).2.2.2.2 n 0 (by simp)).1 _ (aux_sym_7848 j) (aux_sym_2212 j)
  · obtain ⟨s, hs, h1, rfl⟩ := on y hy
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 (hq.ge hs)
    choose l hl using fun j => ((aux_sym_1168 L Ω F t ht hg X b S M hM).1 _).1 (((aux_lem_31098 hon).2 c j).trans h1)
    exact (Submodule.mem_span_range_iff_exists_fun L).2 ⟨l, funext fun i => by
      simpa [Finset.sum_apply] using (comb c l hl i).2.symm⟩

end aux_sym_5167.AuxNs6291.AuxNs105

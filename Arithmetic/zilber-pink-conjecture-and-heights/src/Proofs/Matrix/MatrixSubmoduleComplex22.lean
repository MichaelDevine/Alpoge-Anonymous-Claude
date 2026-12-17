import Proofs.Matrix.MatrixSubmoduleLinearMap62
import Proofs.Matrix.MatrixRingHomComplex14
import Proofs.MvPolynomial.MvpolyMatrixSubmodule52
import Proofs.NumberField.NumberFieldMvpolyPoly137
import Proofs.Scheme.SchemeNumberFieldMvpoly9

set_option autoImplicit false
noncomputable section
namespace AuxNs1671.T
open Matrix aux_sym_6671 aux_sym_6671.aux_sym_2902 aux_sym_6671.aux_sym_2902.aux_sym_6279 AuxNs6218 AuxNs5875 AuxNs5875.AuxNs2714
open aux_sym_4729 (aux_sym_6058 A aux_sym_7604 complexDef_366)
open aux_sym_9078 (aux_sym_5591)
open aux_sym_2832 (aux_sym_2836 co aux_sym_176)
open aux_sym_2832.C (aux_lem_7253 aux_lem_29024)
variable {g r M : ℕ}

theorem prod_lem_92 {𝔲 : aux_sym_2832.Sub r} (𝒟 : aux_sym_2832.AuxNs462 g r M 𝔲) {c c'} (h : aux_sym_5591 c c') : aux_sym_5591 (aux_sym_176 𝒟.α c) fun i => ∏ k, c' k ^ 𝒟.α i k := by
  obtain ⟨N, n⟩ : ∃ N, ∀ i, (𝒟.α i).degree = N :=
    (isEmpty_or_nonempty _).elim (fun _ => ⟨0, isEmptyElim⟩) fun ⟨j⟩ => ⟨_, fun i => (𝒟.hom i j).1⟩
  exact (funext fun i => Finsupp.prod_fintype _ _ fun _ => pow_zero _ : aux_sym_176 𝒟.α c' = _) ▸ aux_sym_2832.C.aux_lem_7989 n h
theorem of_complex_lem_674 {κ ι : Type} {a a' : κ → ℂ} {b : ι → ℂ} {w} (h : aux_sym_5591 a a') (p : aux_sym_5591 (aux_sym_5862 a b) w) :
    ∃ s : ℂ, s ≠ 0 ∧ ∀ i, w i = a' i.1 * (s • b) i.2 :=
  let ⟨s, u, v⟩ := aux_lem_29024 (of_complex_lem_365 (aux_lem_7253 h) ⟨1, one_ne_zero, (one_smul _ _).symm⟩) p
  ⟨s, u, fun i => (congrFun v i).trans (mul_left_comm _ _ _)⟩

variable {B B' : AuxNs6218 g} {B₂ : AuxNs6218 (g + g)} {E₂ : AuxStruct54} {e : Fin B.D.n ⊕ Fin B'.D.n ≃ Fin B₂.D.n} {e₂ : Fin B.E.n ⊕ Fin B'.E.n ≃ Fin E₂.n}
theorem aux_sym_9828 (aux_sym_9551 : auxDef_688 e) {u} (h : u ∈ B₂.D.X) : (fun i => u (e (.inl i))) ∈ B.D.X ∧ (fun i => u (e (.inr i))) ∈ B'.D.X := by
  obtain ⟨_, _, rfl⟩ := aux_sym_1815 e u
  rwa [aux_eq_lem_4363, aux_eq_lem_14707, ← aux_iff_lem_1557 aux_sym_9551]
theorem aux_iff_lem_575 (x : AuxStruct44) (aux_sym_9551 : auxDef_688 e) (aux_sym_9946 : 3 ∣ M) {𝔲 h_step_2034 : aux_sym_2832.Sub r} (𝒟 : aux_sym_2832.AuxNs462 g r M 𝔲) (h_step_43268 : aux_sym_2832.AuxNs462 g r M h_step_2034) {𝒮 h_step_3401}
    (aux_sym_9404 : aux_sym_2832.DetComplexDerivStruct g r M 𝒮) (h_step_20042 : aux_sym_2832.DetComplexDerivStruct (g + g) (r + r) M h_step_3401) {π₁ π₂ : aux_sym_2832.aux_sym_3063 (g + g) (r + r) M → aux_sym_2832.aux_sym_3063 g r M}
    (hπ : ∀ T ∈ aux_sym_2832.aux_sym_10858 g r, ∀ T' ∈ aux_sym_2832.aux_sym_10858 g r, ∀ k, co M (aux_sym_2836 T T') k = co M T (π₁ k) * co M T' (π₂ k))
    (aux_sym_6786 : ∀ k k' : aux_sym_2832.aux_sym_3063 g r M, k.1 = none ∨ k'.1 = none → ∃ i, π₁ i = k ∧ π₂ i = k') {n n' n₂ : ℕ} {θ : _ → Fin n → ℂ} {θ' : _ → Fin n' → ℂ}
    {Θ : _ → Fin n₂ → ℂ} {𝒯 h_step_53088 h_step_6179} (b : B.D.Base M θ 𝒯) (b' : B'.D.Base M θ' h_step_53088) (b₂ : B₂.D.Base M Θ h_step_6179) {𝔥 U} {G : aux_sym_5898 E₂.n} {W}
    (aux_sym_8248 : ∀ (z : B.P r) (z' : B'.P r), aux_sym_7570 (B := B₂) (𝔥, U) (aux_sym_2836 z.1 z'.1, aux_sym_297 e z.2 z'.2) ↔ AuxNs21 B B' e₂ 𝔥 G z z')
    (w : ∀ z, z ∈ W ↔ aux_sym_7570 (B := B₂) (𝔥, U) z) (h_step_39911 : ∀ X, aux_sym_2832.aux_sym_7570 𝔥 X → ∃ T T', X = aux_sym_2836 T T')
    (v : (Fin 𝒟.n × Fin n → ℂ) × (Fin h_step_43268.n × Fin n' → ℂ)) :
    (∃ z z', AuxNs21 B B' e₂ 𝔥 G z z' ∧ aux_sym_5591 (aux_sym_2838 𝒟.θ θ z) v.1 ∧ aux_sym_5591 (aux_sym_2838 h_step_43268.θ θ' z') v.2) ↔ ∃ (c c' : _ → ℂ) (η : _ → ℂ) (t : _ → ℂ) (t' : _ → ℂ),
      (∃ p ∈ aux_sym_1032 M W, aux_sym_5591 (aux_sym_2838 (co M) Θ p) fun i => c (π₁ i.1) * c' (π₂ i.1) * η i.2) ∧
      complexDef_366 B₂.D.X Θ (fun y => θ fun i => y (e (.inl i))) (η, t) ∧ complexDef_366 B₂.D.X Θ (fun y => θ' fun i => y (e (.inr i))) (η, t') ∧
      (∀ i, v.1 i = (∏ k, c k ^ 𝒟.α i.1 k) * t i.2) ∧ ∀ i, v.2 i = (∏ k, c' k ^ h_step_43268.α i.1 k) * t' i.2 := by
  have mm : ∀ (z : B.P r) (z' : B'.P r), AuxNs21 B B' e₂ 𝔥 G z z' → (z.1 ∈ aux_sym_2832.aux_sym_10858 g r ∧ z'.1 ∈ aux_sym_2832.aux_sym_10858 g r) ∧ aux_sym_5035 e z.2 z'.2 ∈ B₂.D.X :=
    fun z z' t => ⟨(aux_sym_2832.LT.AuxNs4376.aux_iff_lem_1123 _ _).1 t.1.1, ((B₂.aux_sym_10405.2.1 _ _).1 ((aux_sym_8248 _ _).2 t).2.1).2⟩
  have aux_sym_8801 : ∀ {κ : Type} (c : κ → ℂ), aux_sym_5591 c c := fun c => ⟨1, one_ne_zero, (one_smul _ _).symm⟩
  refine ⟨?_, ?_⟩
  · rintro ⟨z, z', t, q, q'⟩
    obtain ⟨⟨m, m'⟩, m₂⟩ := mm z z' t
    obtain ⟨s, s0, q⟩ := of_complex_lem_674 (prod_lem_92 𝒟 (aux_sym_8801 _)) q
    obtain ⟨s', h_step_51066, q'⟩ := of_complex_lem_674 (prod_lem_92 h_step_43268 (aux_sym_8801 _)) q'
    refine ⟨co M z.1, co M z'.1, Θ (aux_sym_5035 e z.2 z'.2), s • θ z.2, s' • θ' z'.2, ⟨(aux_sym_2836 z.1 z'.1, aux_sym_297 e z.2 z'.2), ⟨1, one_mem _, 1, one_mem _, _,
      (w _).2 ((aux_sym_8248 _ _).2 t), Prod.ext (aux_sym_2832.aux_sym_324 _).symm (aux_sym_122.aux_sym_324 _).symm⟩, 1, one_ne_zero, funext fun i => ?_⟩,
      ⟨_, m₂, 1, s, one_ne_zero, s0, ?_⟩, ⟨_, m₂, 1, s', one_ne_zero, h_step_51066, ?_⟩, q, q'⟩
    · rw [one_smul, ← hπ _ m _ m']; rfl
    all_goals simp only [one_smul, aux_eq_lem_4363, aux_eq_lem_14707]
  rintro ⟨c, c', η, t, t', ⟨_, ⟨β, k, δ, l, ⟨T, u⟩, o, rfl⟩, pa⟩, ⟨u₁, n₁, s₁, r₁, i₁, j₁, q₁⟩, ⟨aux_sym_2424, n₂, s₂, r₂, i₂, j₂, q₂⟩, q, q'⟩
  replace o := (w _).1 o
  obtain ⟨T, T', rfl⟩ := h_step_39911 T o.1
  obtain ⟨u, u', rfl⟩ := aux_sym_1815 e u
  have aux_sym_3795 := (aux_sym_8248 (T, u) (T', u')).1 o
  obtain ⟨⟨m, m'⟩, m₂⟩ := mm _ _ aux_sym_3795
  replace pa := aux_lem_29024 (of_complex_lem_365 (((h_step_20042.mem β).1 k).2 _ o.1.1)
    ((b₂.sep _ m₂ _ (aux_sym_122.aux_sym_7798 (((x.lv _ M).1 δ).1 l).1 m₂)).2 ⟨δ, l, rfl⟩)) pa
  have n1 := aux_sym_2832.C.aux_lem_29386 h_step_20042 o.1.1
  have aux_sym_6544 := b₂.model.ne _ m₂
  obtain ⟨i, hi⟩ := Function.ne_iff.1 n1
  obtain ⟨j, hj⟩ := Function.ne_iff.1 aux_sym_6544
  have p1 := aux_sym_68 (a' := fun k => c (π₁ k) * c' (π₂ k)) (fun k => ⟨(k, j), rfl, rfl⟩) hj pa n1
  have p2 := aux_sym_68 (π₁ := Prod.snd) (π₂ := Prod.fst) (a' := η) (b' := fun k => c (π₁ k) * c' (π₂ k)) (fun k => ⟨(i, k), rfl, rfl⟩) hi
    (pa.imp fun s h => ⟨h.1, funext fun k => (mul_comm _ _).trans ((congrFun h.2 k).trans (congrArg (s * ·) (mul_comm _ _)))⟩) aux_sym_6544
  rw [show co M (aux_sym_2836 T T') = _ from funext (hπ _ m _ m')] at p1
  obtain ⟨i, hi⟩ := (aux_sym_9404.off _ m).2 none
  obtain ⟨i', hi'⟩ := (aux_sym_9404.off _ m').2 none
  have aux_sym_838 := aux_sym_68 (fun k => aux_sym_6786 k (none, i') (.inr rfl)) hi' p1 (aux_sym_2832.C.aux_lem_29386 aux_sym_9404 m)
  have aux_sym_2364 := aux_sym_68 (b' := c) (a' := c') (fun k => (aux_sym_6786 (none, i) k (.inl rfl)).imp fun _ => And.symm) hi (by simpa only [mul_comm] using p1)
    (aux_sym_2832.C.aux_lem_29386 aux_sym_9404 m')
  have aux_sym_10871 : ∀ v ∈ B₂.D.X, ∀ s : ℂ, s ≠ 0 → η = s • Θ v → aux_sym_5591 (θ u) (θ fun i => v (e (.inl i))) ∧
      aux_sym_5591 (θ' u') (θ' fun i => v (e (.inr i))) := fun v n s s0 h => by
    obtain ⟨γ, d, rfl⟩ := (b₂.sep _ m₂ _ n).1 (aux_lem_29024 p2 (aux_lem_7253 ⟨s, s0, h⟩))
    obtain ⟨ε, d1, ε', d2, rfl⟩ := (aux_iff_lem_81 aux_sym_9551 x.lv aux_sym_9946 _).1 d
    have := (aux_iff_lem_1557 aux_sym_9551 _ _).1 m₂
    exact ⟨(b.sep _ this.1 _ (aux_sym_9828 aux_sym_9551 n).1).2 ⟨ε, d1, by rw [aux_eq_lem_1239, aux_eq_lem_4363]⟩, (b'.sep _ this.2 _ (aux_sym_9828 aux_sym_9551 n).2).2 ⟨ε', d2, by rw [aux_eq_lem_1239, aux_eq_lem_14707]⟩⟩
  exact ⟨_, _, aux_sym_3795, (funext q).symm.subst (of_complex_lem_365 (prod_lem_92 𝒟 aux_sym_838) (aux_lem_29024 (aux_sym_10871 _ n₁ _ i₁ (congrArg Prod.fst q₁)).1 ⟨_, j₁, congrArg Prod.snd q₁⟩)),
    (funext q').symm.subst (of_complex_lem_365 (prod_lem_92 h_step_43268 aux_sym_2364) (aux_lem_29024 (aux_sym_10871 _ n₂ _ i₂ (congrArg Prod.fst q₂)).2 ⟨_, j₂, congrArg Prod.snd q₂⟩))⟩

set_option maxHeartbeats 400000 in
theorem aux_lem_30204 (a : AuxStruct182) (x : AuxStruct44) (l1 : finrankDef_40) (go : aux_sym_2832.auxDef_13305 8) (mu : AuxNs893.auxDef_7275) (aux_sym_10448 : aux_sym_4729.AuxNs4685.auxDef_5249)
    (fa : ∀ S, auxDef_37 S → ∀ g M, AuxNs893.AuxNs34 8 g M → ∀ i : aux_sym_6119 g M, Nonempty (aux_sym_4940 S i)) : auxDef_8732 := by
  rintro F S aux_sym_3843 ⟨pd, ht⟩ g M lv ⟨r, 𝔲, 𝒟, B⟩ f R ⟨aux_sym_8806, aux_sym_6198⟩ h_step_2034 h_step_43268 B' E₂ e₂ 𝔥 G ⟨ft', sa'⟩ p₂ s₂ h_step_26974 ⟨N, aux_sym_1545, aux_sym_9054⟩ h_step_39911
  dsimp only at *
  have aux_sym_8744 := aux_sym_3843.aux_sym_8744.toAuxStruct114
  obtain ⟨aux_sym_8675, aux_sym_533, rR, aux_sym_2561⟩ := AuxNs893.aux_sym_9622.aux_sym_7269 lv aux_sym_8806.1
  replace aux_sym_8675 : aux_sym_6058 R := aux_sym_8675
  have aux_sym_9946 : 3 ∣ M := (Nat.dvd_factorial three_pos (le_trans (by omega) (aux_sym_3620.aux_le_lem_6896 9 (g + 65536)))).trans lv.2
  obtain ne | ⟨z₀, h_step_21333, t₀⟩ := (em (∃ z z' : _ × _, AuxNs21 (r := r) B B' e₂ 𝔥 G z z')).symm
  · exact fun _ _ _ _ _ ⟨z, z', t, _⟩ => absurd ⟨z, z', t⟩ ne
  have aux_sym_7689 : R + R ≤ F R := (aux_sym_4729.K.aux_le_lem_3231 aux_sym_8675 _).trans ((AuxNs5875.aux_le_lem_6523 (by omega) R).trans (aux_sym_8744.le R))
  have a2 := aux_lt_lem_777 aux_sym_8744 (F R)
  have a7 : F (F R) ≤ F^[5] (F (F R)) := aux_le_lem_8743 aux_sym_8744 (Nat.zero_le 5) _
  have h_step_54721 := aux_sym_8806.1.2
  obtain ⟨D₂, e, aux_sym_9551, sd⟩ := pd B.D B'.D R aux_sym_6198.1 sa'.1
  obtain ⟨B₂, rfl, aux_sym_6682⟩ := aux_sym_3843.aux_sym_7690 (g + g) D₂ (F R) (by omega) sd
  obtain ⟨U, aux_sym_1596, aux_sym_8248⟩ := aux_iff_lem_1767 (r := r) a x aux_sym_10448 aux_sym_8744 aux_sym_3843.red aux_sym_9551 p₂ (aux_lem_4814 aux_sym_6198 (by omega)) (aux_lem_4814 sa' (by omega)) aux_sym_6682 (aux_lem_30134 s₂ (by omega)) G
  replace aux_sym_1596 := aux_sym_1596 N (by omega) _ (L.aux_lem_4423 t₀.2) aux_sym_9054
  replace aux_sym_8248 := aux_sym_8248 𝔥
  have fin : A 1 (F (F^[5] (F (F R)))) ≤ aux_sym_4729.aux_sym_8270 F R := ((AuxNs5875.aux_le_lem_6523 (by omega) _).trans (aux_sym_8744.le _)).trans
    ((aux_le_lem_9924 aux_sym_8744 (aux_le_lem_9924 aux_sym_8744 (m := 7) le_rfl)).trans (aux_le_lem_8743 aux_sym_8744 (by omega) R))
  generalize F^[5] _ = Y at a7 aux_sym_1596 fin
  have aux_sym_10625 := aux_lt_lem_777 aux_sym_8744 Y
  have y : aux_sym_6058 Y := le_trans aux_sym_8675 (by omega)
  obtain ⟨c, 𝒮, hg⟩ := (go g).up M lv
  obtain ⟨c₂, h_step_3401, hg₂⟩ := (go (g + g)).aux_decl_394 M lv
  have aux_sym_9404 := a.b.aux_sym_9596 g r M c 𝒮 hg
  have h_step_20042 := a.b.aux_sym_9596 _ (r + r) M c₂ h_step_3401 hg₂
  obtain ⟨π₁, π₂, hπ, aux_sym_6786⟩ := (a.b.hB1 g r).2 g r M
  obtain ⟨h_step_169, d1, d2⟩ := mu _ M c₂ h_step_3401 hg₂ (r + r) ⊥ (F R) sd.1 (by omega) (by omega) (by omega)
    (fun S h => (Submodule.mem_bot ℚ).1 h ▸ isSymm_zero) bot_le
  have aux_sym_755 := (aux_le_lem_461 aux_sym_8744 (m := 1) (R := R) (k := 4) sd.1 le_rfl).trans a7
  obtain ⟨f₂⟩ := fa S aux_sym_3843.aux_sym_6827 _ M lv.aux_decl_394 ⟨r + r, ⊥, h_step_169, B₂⟩
  have H := ht _ M lv.aux_decl_394 _ f₂ Y ⟨⟨⟨aux_sym_8806.1.1.trans (by omega), show g + g + (r + r) ≤ Y by omega⟩, d1.trans aux_sym_755, fun i => (d2 i).trans aux_sym_755, bot_le⟩,
    aux_lem_4814 aux_sym_6682 a7⟩ (𝔥, U) _ ((aux_sym_8248 _ _).2 t₀) ⟨aux_sym_2832.aux_lem_21235 h_step_26974 (by omega), aux_sym_1596⟩
  have w := (((l1 _ (r + r) B₂).2 (𝔥, U) _).1 ((aux_sym_8248 _ _).2 t₀)).2
  have aux_sym_2908 : aux_sym_4729.AuxNs34 M Y := ⟨lv.1, aux_sym_9946, by omega⟩
  have h_step_31792 := aux_lem_30134 aux_sym_6198.1 (show R ≤ Y by omega)
  have h_step_34312 := aux_lem_30134 sa'.1 (show R ≤ Y by omega)
  have aux_sym_4639 := aux_lem_30134 aux_sym_6682.1 a7
  obtain ⟨α, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := aux_sym_3763 (fun i => e (.inl i)) y (fun u h => (aux_sym_9828 aux_sym_9551 h).1) fun u v => by
    obtain ⟨_, _, rfl⟩ := aux_sym_1815 e u
    obtain ⟨_, _, rfl⟩ := aux_sym_1815 e v
    rw [aux_eq_lem_15649 aux_sym_9551, aux_eq_lem_4363, aux_eq_lem_4363, aux_eq_lem_4363]
  obtain ⟨α', k1', aux_sym_1630, h_step_43483⟩ := aux_sym_3763 (fun i => e (.inr i)) y (fun u h => (aux_sym_9828 aux_sym_9551 h).2) fun u v => by
    obtain ⟨_, _, rfl⟩ := aux_sym_1815 e u
    obtain ⟨_, _, rfl⟩ := aux_sym_1815 e v
    rw [aux_eq_lem_15649 aux_sym_9551, aux_eq_lem_14707, aux_eq_lem_14707, aux_eq_lem_14707]
  have aux_sym_10825 := aux_sym_3843.nm.aux_sym_8744 _ _ α 0 M M Y aux_sym_4639 h_step_31792 aux_sym_2908 aux_sym_2908 aux_sym_5336 (fun _ => aux_sym_4729.AuxNs924.aux_sym_738 (le_trans (by decide) y)) aux_sym_5555
  have G2 := aux_sym_3843.nm.aux_sym_8744 _ _ α' 0 M M Y aux_sym_4639 h_step_34312 aux_sym_2908 aux_sym_2908 k1' (fun _ => aux_sym_4729.AuxNs924.aux_sym_738 (le_trans (by decide) y)) aux_sym_1630
  simp only [aux_sym_3657, h_step_43483] at aux_sym_10825 G2
  have u1 := (AuxNs5875.aux_le_lem_6523 (m := 1) (by omega) Y).trans (aux_sym_8744.le Y)
  have := complex_prod_eq_of_card_lem_2 (le_trans y aux_sym_10625.le) π₁ π₂ (fun i k => 𝒟.α i k) (fun i k => h_step_43268.α i k) ⟨(aux_sym_4128 y (by omega) (by omega) aux_sym_2908.2.2).trans u1,
    (aux_sym_4128 y (by omega) (by omega) aux_sym_2908.2.2).trans u1, aux_sym_8806.2.1.trans (by omega), ft'.2.1.trans (by omega), (aux_sym_3843.nm.nm _ M Y h_step_31792 aux_sym_2908).r,
    (aux_sym_3843.nm.nm _ M Y h_step_34312 aux_sym_2908).r, (aux_sym_3843.nm.nm _ M Y aux_sym_4639 aux_sym_2908).r⟩ (fun i k => (Finsupp.le_degree k _).trans ((aux_sym_8806.2.2.1 i).trans (by omega)))
    (fun i k => (Finsupp.le_degree k _).trans ((ft'.2.2.1 i).trans (by omega))) H aux_sym_10825 G2
  exact of_complex_lem_255 this fin (aux_iff_lem_575 x aux_sym_9551 aux_sym_9946 𝒟 h_step_43268 aux_sym_9404 h_step_20042 hπ aux_sym_6786 ((S.C _).base M lv.1 aux_sym_9946).1 ((S.C _).base M lv.1 aux_sym_9946).1
    ((S.C _).base M lv.1 aux_sym_9946).1 aux_sym_8248 w h_step_39911)

end AuxNs1671.T

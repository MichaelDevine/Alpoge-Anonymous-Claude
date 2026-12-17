import Proofs.IntermediateField.IntermediateFieldMatrixLinearMapEq4

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.LT.A
open Matrix aux_sym_6671.L aux_sym_6671.Lie Complex
variable {n r : ℕ} {L : MatrixSumStruct n} {E : IntermediateField ℚ ℂ} {A : Matrix (Fin r) (Fin r) ℤ} {J : aux_sym_3583 n ℝ}

theorem eq_of_complex_lem_98 {e f : Fin r → aux_sym_3583 n ℂ} {c : Fin r → ℂ} (t : AuxNs2322 L E A e f c) (cm : aux_sym_3590 E) (aux_sym_1814 : aux_sym_7490 A ∧ 0 < r) (F : aux_decl_960 L E e f) {J : aux_sym_3583 n ℝ} {μ : aux_sym_5908 → Fin r → ℤ}
    (h : ∀ σ i, B L (aux_sym_135 J) (S σ (e i)) = (I * μ σ i) • S σ (e i))
    (g : ∀ W, Lie.Sub L W → (∀ σ, ∀ x ∈ aux_sym_5737 L e f, S σ x ∈ W) → ⊤ ≤ W) : ∃ P : AuxNs2409 L J E A ⊤, P.aux_sym_142 ∧ P.μ = μ ∧ P.e = e ∧ P.f = f := by
  have aux_sym_5862 : ∀ x, x ∈ aux_sym_13 (⊤ : aux_sym_5898 n) := fun x => aux_lem_3956.2 fun _ => trivial
  refine ⟨⟨e, f, c, μ, aux_sym_1814, fun i => ⟨t.e0 i, fun k => ⟨t.aux_sym_5495 i k, t.aux_sym_2417 i k⟩, t.aux_sym_3644 i⟩, fun i j =>
    ⟨(t.he i j).trans (Int.cast_smul_eq_zsmul ℂ _ _), t.aux_sym_2110 i j⟩, h, fun σ i j => ?_, ⟨⟨fun _ _ _ _ => aux_sym_5862 _, fun _ _ => aux_sym_5862 _⟩,
    fun W w => le_top.trans (g W w.1 fun σ x a => aux_mem_lem_1558 w.1 (fun i => ⟨w.2 σ i, by
      rw [t.AuxNs367]; exact W.smul_mem _ (w.2 _ i)⟩) a)⟩, fun W aux_sym_3055 aux_sym_2416 σ i j => (F σ).elim
    (fun p => aux_le_lem_4531 aux_sym_3055 aux_sym_2416 (aux_mem_lem_252 (t.mem_of_complex_lem_135 cm p (aux_mem_lem_1976 i)) (aux_mem_lem_1976 j))) fun p => Set.mem_of_eq_of_mem (p i j).1 W.zero_mem⟩, F, rfl, rfl, rfl⟩
  show B L (S σ (B L (e i) (f i))) (B L (e j) (f j)) = 0
  by_cases p : aux_sym_360 E σ (.refl ℂ)
  · rcases aux_sym_360.aux_sym_105 cm p.symm with k | k
    · rw [((t.aux_sym_5495 i).aux_sym_1028 (t.aux_sym_2417 i)).congr k]; exact t.aux_sym_260 i j
    · rw [((t.aux_sym_5495 i).aux_sym_1028 (t.aux_sym_2417 i)).conj k, show S aux_sym_4629 (S (.refl ℂ) (B L (e i) (f i))) = _ from t.aux_sym_76 i, map_neg, LinearMap.neg_apply, t.aux_sym_260, neg_zero]
  · exact t.aux_sym_1126 F p (aux_mem_lem_252 (aux_mem_lem_1976 i) (aux_mem_lem_1644 i)) (aux_mem_lem_252 (aux_mem_lem_1976 j) (aux_mem_lem_1644 j))
theorem linear_map_complex_eq_zero_lem_3 {e f : Fin r → aux_sym_3583 n ℂ} {c : Fin r → ℂ} (t : AuxNs2322 L E A e f c) (cm : aux_sym_3590 E) {i : Fin r} (Ne : aux_sym_7762 L (e i))
    (Nf : aux_sym_7762 L (f i)) {x l : ℂ} (x1 : x ∈ E) (aux_sym_9368 : star x = x) (l1 : l ∈ E) (aux_sym_1247 : star l = l) (hl : l * (1 - c i * x ^ 2) = 1) :
    ∃ (g : aux_sym_3583 n ℂ →ₗ[ℂ] aux_sym_3583 n ℂ) (c' : Fin r → ℂ), (∀ v, g v = X L ((c i * x) • f i) (X L ((x * l) • e i) v)) ∧
      AuxNs2322 L E A (g ∘ e) (g ∘ f) c' ∧ (∀ u v, g (B L u v) = B L (g u) (g v)) ∧
      (∀ v ∈ aux_sym_5737 L e f, g v ∈ aux_sym_5737 L e f) ∧ aux_sym_5737 L e f ≤ aux_sym_5737 L (g ∘ e) (g ∘ f) ∧
      g (B L (e i) (f i)) = (2 * l - 1) • B L (e i) (f i) - (2 * (x * l)) • (e i - c i • f i) ∧
      ∀ (σ : aux_sym_5908) z v (a : ℂ), B L z (S σ (e i)) = 0 → B L z (S σ (f i)) = 0 → B L z (S σ v) = a • S σ v →
        B L z (S σ (g v)) = a • S σ (g v) := by
  have hf : B L (B L (e i) (f i)) (f i) = -(2 : ℂ) • f i := by rw [t.aux_sym_106, t.two]; simp
  obtain ⟨g, hg⟩ : ∃ g : aux_sym_3583 n ℂ →ₗ[ℂ] aux_sym_3583 n ℂ, ∀ v, g v = X L ((c i * x) • f i) (X L ((x * l) • e i) v) :=
    ⟨X L _ ∘ₗ X L _, fun _ => rfl⟩
  have aux_sym_9892 : ∀ u v, g (B L u v) = B L (g u) (g v) := fun u v => by rw [hg, hg, hg, eq_of_complex_lem_1079 (Ne.smul _), eq_of_complex_lem_1079 (Nf.smul _)]
  have h_step_857 : ∀ v, AuxStruct101 E v → AuxStruct101 E (g v) := fun v a =>
    by rw [hg]; exact aux_lem_27194 ((t.aux_sym_2417 i).smul (mul_mem (t.aux_sym_9789 i cm) x1)) (aux_lem_27194 ((t.aux_sym_5495 i).smul (mul_mem x1 l1)) a)
  have inj : ∀ w v, aux_sym_7762 L w → X L w v = 0 → v = 0 := fun w v N z => by
    have := eq_of_complex_lem (N.smul (-1)) v
    rwa [neg_one_smul, neg_neg, z, map_zero, eq_comm] at this
  have : ∀ j, ∃ s : ℂ, S aux_sym_4629 (g (e j)) = s • g (f j) := fun j => by
    obtain ⟨s, hs⟩ : ∃ s : ℂ, X L (x • e i) (X L ((x * l * c i) • f i) (f j)) = s • g (f j) := by
      rw [hg]
      obtain rfl | d := eq_or_ne i j
      exacts [⟨_, (aux_sym_4295 rfl hf hl (t.aux_decl_116 i)).1⟩, aux_sym_6793 rfl hf hl Nf (t.aux_sym_2110 i j d) (t.aux_sym_106 j i)]
    refine ⟨c j * s, ?_⟩
    rw [hg (e j), eq_of_complex_lem_433, eq_of_complex_lem_433, eq_of_complex_lem_864, eq_of_complex_lem_864, t.aux_sym_3644, t.aux_sym_3644, t.sf, aux_lem_18036, aux_lem_18036, star_mul', star_mul', aux_sym_9368, aux_sym_1247, t.aux_decl_24, smul_smul, smul_smul,
      mul_right_comm, mul_inv_cancel₀ (t.aux_sym_65 i), one_mul, map_smul, map_smul, hs, smul_smul]
  choose c' hc using this
  have aux_sym_5495 := fun a : ℂ => (aux_sym_5737 L e f).smul_mem a (aux_mem_lem_1976 i)
  have aux_sym_2417 := fun a : ℂ => (aux_sym_5737 L e f).smul_mem a (aux_mem_lem_1644 i)
  refine ⟨g, c', hg, ⟨t.two, fun j z => t.e0 j (inj _ _ (Ne.smul _) (inj _ _ (Nf.smul _) ((hg _).symm.trans z))), fun j => h_step_857 _ (t.aux_sym_5495 j),
    fun j => h_step_857 _ (t.aux_sym_2417 j), hc, fun a b => ?_, fun a b d => ?_⟩, aux_sym_9892, fun v a => Set.mem_of_eq_of_mem (hg v) (aux_mem_lem_1690 aux_lem_24185 (aux_sym_2417 _) (aux_mem_lem_1690 aux_lem_24185 (aux_sym_5495 _) a)),
    fun v a => ?_, (hg _).trans (aux_sym_4295 rfl hf hl (t.aux_decl_116 i)).2, fun σ z v a aux_sym_7014 aux_sym_619 aux_sym_2634 => ?_⟩
  · simp only [Function.comp, ← aux_sym_9892, t.he, map_smul]
  · simp only [Function.comp, ← aux_sym_9892, t.aux_sym_2110 a b d, map_zero]
  · have : g _ ∈ aux_sym_5737 L (g ∘ e) (g ∘ f) := aux_le_lem_4531 (comap_of_linear_map_complex_lem aux_sym_9892 aux_lem_24185) (fun j => ⟨aux_mem_lem_1976 j, aux_mem_lem_1644 j⟩)
      (aux_mem_lem_1690 aux_lem_24185 (neg_mem (aux_sym_5495 (x * l))) (aux_mem_lem_1690 aux_lem_24185 (neg_mem (aux_sym_2417 (c i * x))) a))
    rwa [hg, eq_of_complex_lem (Ne.smul _), eq_of_complex_lem (Nf.smul _)] at this
  · rw [hg, eq_of_complex_lem_433, eq_of_complex_lem_433, eq_of_complex_lem_438 (by rw [eq_of_complex_lem_864, map_smul, aux_sym_619, smul_zero]), eq_of_complex_lem_438 (by rw [eq_of_complex_lem_864, map_smul, aux_sym_7014, smul_zero]), aux_sym_2634,
      map_smul (X L _), map_smul (X L _)]
open Classical in
theorem lt_of_complex_finset_lem_2 (cm : aux_sym_3590 E) (σ : aux_sym_5908) {c x : ℂ} (aux_sym_9789 : c ∈ E) (cr : star c = c) (x1 : x ∈ E) (aux_sym_9368 : star x = x) (aux_sym_9616 : 1 < (σ c).re * (σ x).re ^ 2)
    (aux_sym_647 : ∀ ρ, ¬ aux_sym_360 E ρ σ → |(ρ c).re * (ρ x).re ^ 2| < 1) (T : Finset aux_sym_5908) : ∃ l ∈ E, star l = l ∧
    l * (1 - c * x ^ 2) = 1 ∧ ∀ ρ ∈ T, ∀ ε : ℝ, (ε = if aux_sym_360 E ρ σ then -1 else 1) → 0 < ε * (2 * (ρ l).re - 1) ∧
      (ε * (2 * (ρ l).re - 1)) ^ 2 - 4 * (ρ c).re * (ε * ((ρ x).re * (ρ l).re)) ^ 2 = 1 := by
  have rc := fun σ => complex_eq_lem_451 cm σ aux_sym_9789 cr
  have aux_sym_10513 := fun σ => complex_eq_lem_451 cm σ x1 aux_sym_9368
  obtain ⟨l, l1, aux_sym_1247, hl⟩ : ∃ l ∈ E, star l = l ∧ l * (1 - c * x ^ 2) = 1 := ⟨_, inv_mem (sub_mem (one_mem E)
    (mul_mem aux_sym_9789 (pow_mem x1 2))), by rw [star_inv₀, star_sub, star_one, star_mul', star_pow, aux_sym_9368, cr], inv_mul_cancel₀ fun z =>
      aux_sym_9616.ne (ofReal_injective (by push_cast; rw [rc, aux_sym_10513, ← map_pow, ← map_mul, ← sub_eq_zero.1 z, map_one]))⟩
  refine ⟨l, l1, aux_sym_1247, hl, fun ρ _ ε e => ?_⟩
  have k : (ρ l).re * (1 - (ρ c).re * (ρ x).re ^ 2) = 1 := ofReal_injective (by
    push_cast; rw [rc, aux_sym_10513, complex_eq_lem_451 cm ρ l1 aux_sym_1247]; simpa using congrArg ρ hl)
  rw [e]
  split_ifs with p
  · rw [← p _ aux_sym_9789 cr, ← p _ x1 aux_sym_9368] at aux_sym_9616
    exact ⟨by by_contra! h; nlinarith, by linear_combination 4 * (ρ l).re * k⟩
  · obtain ⟨u, v⟩ := abs_lt.1 (aux_sym_647 ρ p)
    exact ⟨by by_contra! h; nlinarith, by linear_combination 4 * (ρ l).re * k⟩
theorem aux_lem_5119 (cm : aux_sym_3590 E) (aux_sym_5952 : J ∈ aux_sym_8060 L) (P : AuxNs2409 L J E A ⊤) (F : P.aux_sym_142) (σ₀ : aux_sym_5908) (i : Fin r) {x : ℂ} (x1 : x ∈ E)
    (aux_sym_9368 : star x = x) (aux_sym_9616 : 0 < (σ₀ (P.c i)).re → 1 < (σ₀ (P.c i)).re * (σ₀ x).re ^ 2)
    (aux_sym_647 : ∀ ρ, ¬ aux_sym_360 E ρ σ₀ → |(ρ (P.c i)).re * (ρ x).re ^ 2| < 1) {Q Q' : aux_sym_3583 n ℂ → Prop} (q0 : ∀ j, Q (P.e j) ∧ Q (P.f j))
    (aux_sym_1323 : ∀ v, Q v → Q' v ∧ Q' (X L ((P.c i * x) • P.f i) (X L ((x * (1 - P.c i * x ^ 2)⁻¹) • P.e i) v))) :
    ∃ J' ∈ aux_sym_94 L J, ∃ P' : AuxNs2409 L J' E A ⊤, P'.aux_sym_142 ∧ (∀ j, Q' (P'.e j) ∧ Q' (P'.f j)) ∧ (∀ j, P'.μ σ₀ j = P.μ σ₀ j - A j i * P.μ σ₀ i) ∧
      ∀ σ, ¬ aux_sym_360 E σ σ₀ → P'.μ σ = P.μ σ := by
  by_cases m0 : P.μ σ₀ i = 0
  · exact ⟨J, mem_connectedComponentIn aux_sym_5952, P, F, fun j => ⟨(aux_sym_1323 _ (q0 j).1).1, (aux_sym_1323 _ (q0 j).2).1⟩, by simp [m0], fun _ _ => rfl⟩
  classical
  obtain ⟨θ, h_step_28617, -, h_step_41897, h_step_18029, T, T1, aux_sym_1183⟩ := aux_sym_734 cm
  have t := aux_sym_9805 P
  replace F : aux_decl_960 L E P.e P.f := F
  have rc := fun σ => complex_eq_lem_451 cm σ (t.aux_sym_9789 i cm) (t.aux_decl_24 i)
  obtain ⟨m1, c1, -⟩ := aux_sym_7381 cm P σ₀ i aux_sym_5952 (fun _ _ => rfl) m0
  obtain ⟨Ne, Nf⟩ := aux_sym_7934 cm P σ₀ i aux_sym_5952 m1
  obtain ⟨l, l1, aux_sym_1247, hl, xl⟩ := lt_of_complex_finset_lem_2 cm σ₀ (t.aux_sym_9789 i cm) (t.aux_decl_24 i) x1 aux_sym_9368 (aux_sym_9616 c1) aux_sym_647 T
  rw [← eq_inv_of_mul_eq_one_left hl] at aux_sym_1323
  have aux_sym_10513 := fun σ => complex_eq_lem_451 cm σ x1 aux_sym_9368
  have aux_sym_1168 := fun σ => complex_eq_lem_451 cm σ l1 aux_sym_1247
  obtain ⟨g, c', hg, t', aux_sym_9892, aux_sym_3884, aux_sym_1876, aux_sym_6347, aux_sym_9587⟩ := linear_map_complex_eq_zero_lem_3 t cm Ne Nf x1 aux_sym_9368 l1 aux_sym_1247 hl
  obtain ⟨ε, hε⟩ : ∃ ε : aux_sym_5908 → ℝ, ∀ σ, ε σ = if aux_sym_360 E σ σ₀ then -1 else 1 := ⟨_, fun _ => rfl⟩
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : aux_sym_5908 → aux_sym_3583 n ℂ, ∀ σ, Δ σ = (P.μ σ i * I / 2) •
    ((ε σ : ℂ) • S σ (g (B L (P.e i) (P.f i))) - S σ (B L (P.e i) (P.f i))) := ⟨_, fun _ => rfl⟩
  have hW := aux_mem_lem_252 (L := L) (aux_mem_lem_1976 (e := P.e) (f := P.f) i) (aux_mem_lem_1644 i)
  have off : ∀ σ ∈ T, ∀ T' ⊆ T, σ ∉ T' → ∀ z ∈ aux_sym_5737 L P.e P.f, B L (aux_sym_135 J + ∑ ρ ∈ T', Δ ρ) (S σ z) = B L (aux_sym_135 J) (S σ z) :=
    fun σ m T' s d z w => by
      rw [map_add, LinearMap.add_apply, map_sum, LinearMap.sum_apply, Finset.sum_eq_zero, add_zero]
      intro ρ k
      have p : ¬ aux_sym_360 E ρ σ := fun p => d (aux_sym_1183 ρ (s k) σ m (p θ h_step_28617 h_step_41897) ▸ k)
      simp only [hΔ, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, t.aux_sym_1126 F p hW w, t.aux_sym_1126 F p (aux_sym_3884 _ hW) w,
        smul_zero, sub_zero]
  have ind : ∀ T' ⊆ T, ∃ y ∈ aux_sym_94 L J, aux_sym_135 y = aux_sym_135 J + ∑ σ ∈ T', Δ σ := fun T' => by
    induction T' using Finset.induction_on with
    | empty => exact fun _ => ⟨J, mem_connectedComponentIn aux_sym_5952, by simp⟩
    | insert σ T' d ih =>
      intro s
      obtain ⟨m, s⟩ := Finset.insert_subset_iff.1 s
      obtain ⟨y, aux_sym_2778, y2⟩ := ih s
      rw [Finset.sum_insert d, add_left_comm, ← y2, hΔ, add_comm]
      by_cases z : P.μ σ i = 0
      · exact ⟨y, aux_sym_2778, by simp [z]⟩
      obtain ⟨y', a, b⟩ := (aux_sym_7381 cm P σ i (connectedComponentIn_subset _ _ aux_sym_2778) (by rw [y2]; exact off σ m T' s d) z).2.2 _ _
        (xl σ m _ (hε σ)).1 (xl σ m _ (hε σ)).2
      refine ⟨y', aux_mem_lem_2612 aux_sym_2778 a, b.trans ?_⟩
      push_cast
      simp only [aux_sym_6347, map_sub, eq_of_complex_lem_864, map_mul, map_one, map_ofNat, rc, aux_sym_10513, aux_sym_1168]
      module
  obtain ⟨y, aux_sym_2778, y2⟩ := ind T subset_rfl
  have hd : ∀ σ ∈ T, ∀ j, B L (aux_sym_135 y) (S σ (g (P.e j))) =
      (I * (P.μ σ j - if aux_sym_360 E σ σ₀ then A j i * P.μ σ i else 0 : ℤ)) • S σ (g (P.e j)) := fun σ m j => by
    have a := aux_sym_9587 σ (aux_sym_135 J - (P.μ σ i * I / 2) • S σ (B L (P.e i) (P.f i))) (P.e j) (I * P.μ σ j - P.μ σ i * I / 2 * A j i) ?_ ?_ ?_
    · have b := congrArg (fun v => S σ (g v)) (t.he j i)
      beta_reduce at b
      rw [aux_sym_9892, aux_eq_lem_8101, map_smul, eq_of_complex_lem_864, map_intCast] at b
      rw [y2, ← Finset.add_sum_erase T _ m, add_left_comm, map_add, LinearMap.add_apply,
        off σ m _ (T.erase_subset σ) (T.notMem_erase σ) _ (aux_sym_3884 _ (aux_mem_lem_1976 j)), hΔ, hε]
      simp only [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, b] at a ⊢
      split_ifs <;> push_cast <;> linear_combination (norm := module) a
    all_goals
      simp only [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, aux_sym_10470, aux_sym_3593, aux_sym_4448, aux_sym_7270 P cm, t.two]
      push_cast; module
  have F' : ∀ σ, ¬ aux_sym_360 E σ (.refl ℂ) → ∀ u ∈ aux_sym_5737 L P.e P.f, ∀ v ∈ aux_sym_5737 L P.e P.f, B L (S σ (g u)) (g v) = 0 := fun σ p u a v b =>
    (t.aux_sym_1126 F p (aux_sym_3884 u a) (aux_sym_3884 v b) :)
  have k := eq_of_complex_lem_98 t' cm P.aux_sym_1814 (fun σ => (em _).imp_right fun p a b => ⟨F' σ p _ (aux_mem_lem_1976 a) _ (aux_mem_lem_1976 b),
    F' σ p _ (aux_mem_lem_1976 a) _ (aux_mem_lem_1644 b)⟩) (J := y) (μ := fun σ j => P.μ σ j - if aux_sym_360 E σ σ₀ then A j i * P.μ σ i else 0)
    (fun ρ j => ?_) fun W s h x _ => gen P s (fun σ j => h σ _ (aux_sym_1876 (aux_mem_lem_1976 j))) (aux_lem_3956.2 fun _ => trivial)
  · obtain ⟨P', a, b, e1, e2⟩ := k
    exact ⟨y, aux_sym_2778, P', a, fun j => by rw [e1, e2, Function.comp, Function.comp, hg, hg]; exact ⟨(aux_sym_1323 _ (q0 j).1).2, (aux_sym_1323 _ (q0 j).2).2⟩, fun j => by rw [b]; exact congrArg _ (if_pos fun _ _ _ => rfl), fun σ p => by
      rw [b]; exact funext fun j => by simp only [if_neg p, sub_zero]⟩
  obtain ⟨σ, m, p⟩ := T1 ρ
  replace p := h_step_18029 _ _ p
  have q : aux_sym_360 E ρ σ₀ ↔ aux_sym_360 E σ σ₀ := forall₃_congr fun u v w => by rw [p u v w]
  simp only [q]
  rcases p.aux_sym_105 cm with k | k
  · rw [(t'.aux_sym_5495 j).congr k, aux_lem_13469 P k]; exact hd σ m j
  · rw [(t'.aux_sym_5495 j).conj k, aux_eq_lem_13864 P k]
    refine (aux_eq_lem_13209 (hd σ m j)).trans (congrArg (fun a : ℤ => (I * a) • _) ?_)
    simp only [Pi.neg_apply]
    split_ifs <;> ring
end aux_sym_6671.LT.A

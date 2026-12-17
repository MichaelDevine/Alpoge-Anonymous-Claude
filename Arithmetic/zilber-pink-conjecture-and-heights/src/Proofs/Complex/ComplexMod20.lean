import Proofs.Matrix.MatrixDetTrace6

set_option autoImplicit false
namespace AuxNs1671.C
open aux_sym_2832
variable {A B : Type} {X : Set A} {Y : Set B} {φ : A → B} {𝓕 : Set (A → ℂ)} {𝓖 : Set (B → ℂ)}

theorem aux_sym_7200 (hφ : Set.MapsTo φ X Y) (h2 : ∀ f' ∈ 𝓖, ∃ f ∈ 𝓕, ∀ p ∈ X, f p = 0 ↔ f' (φ p) = 0) (W : Set B) :
    aux_sym_223 Y 𝓖 W → aux_sym_223 X 𝓕 (X ∩ φ ⁻¹' W) := by
  rintro ⟨U, hU, rfl⟩
  refine ⟨{f ∈ 𝓕 | ∃ f' ∈ U, ∀ p ∈ X, f p = 0 ↔ f' (φ p) = 0}, fun f hf => hf.1, Set.ext fun p =>
    ⟨fun h => ⟨h.1, fun f ⟨_, f', a, b⟩ => (b p h.1).2 (h.2.2 f' a)⟩, fun h => ⟨h.1, hφ h.1, fun f' a => ?_⟩⟩⟩
  obtain ⟨f, b, c⟩ := h2 f' (hU a)
  exact (c p h.1).1 (h.2 f ⟨b, f', a, c⟩)

theorem aux_sym_5657 (hφ : Set.MapsTo φ X Y) (h1 : ∀ f ∈ 𝓕, ∃ f' ∈ 𝓖, ∀ p ∈ X, f p = 0 ↔ f' (φ p) = 0) (W : Set A) :
    aux_sym_223 X 𝓕 W → ∃ W', aux_sym_223 Y 𝓖 W' ∧ W = X ∩ φ ⁻¹' W' := by
  rintro ⟨U, hU, rfl⟩
  refine ⟨_, ⟨{f' ∈ 𝓖 | ∃ f ∈ U, ∀ p ∈ X, f p = 0 ↔ f' (φ p) = 0}, fun f hf => hf.1, rfl⟩, Set.ext fun p =>
    ⟨fun h => ⟨h.1, hφ h.1, fun f' ⟨_, f, a, b⟩ => (b p h.1).1 (h.2 f a)⟩, fun h => ⟨h.1, fun f a => ?_⟩⟩⟩
  obtain ⟨f', b, c⟩ := h1 f (hU a)
  exact (c p h.1).2 (h.2.2 f' ⟨b, f, a, c⟩)

theorem aux_sym_3069 {S : Set A → Prop} {T : Set B → Prop} {R : A → A → Prop} {R' : B → B → Prop} {n : ℕ} (hφ : φ '' X = Y)
    (c1 : ∀ W, aux_sym_223 Y 𝓖 W → aux_sym_223 X 𝓕 (X ∩ φ ⁻¹' W)) (c2 : ∀ W, aux_sym_223 X 𝓕 W → ∃ W', aux_sym_223 Y 𝓖 W' ∧ W = X ∩ φ ⁻¹' W')
    (hS : ∀ W, S W ↔ ∃ W', T W' ∧ W = X ∩ φ ⁻¹' W') (hR : ∀ p ∈ X, ∀ q, R p q ↔ q ∈ X ∧ R' (φ p) (φ q)) :
    AuxNs6434 Y 𝓖 T R' n → AuxNs6434 X 𝓕 S R n := by
  intro ⟨⟨aux_sym_7014, aux_sym_619, aux_sym_2634, aux_sym_6603, h_step_14060⟩, h_step_36088, h_step_43116⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Set B → Set A, ∀ W, X ∩ φ ⁻¹' W = Φ W := ⟨_, fun _ => rfl⟩
  simp only [hΦ] at hS c1 c2
  have mem : ∀ W p, p ∈ Φ W ↔ p ∈ X ∧ φ p ∈ W := fun W p => by rw [← hΦ]; rfl
  have h_step_14308 : ∀ p ∈ X, φ p ∈ Y := fun p hp => hφ ▸ ⟨p, hp, rfl⟩
  have aux_sym_2906 : ∀ W, aux_sym_223 Y 𝓖 W → W ⊆ Y := by
    rintro _ ⟨U, -, rfl⟩
    exact fun p hp => hp.1
  have mono : ∀ {W Z}, W ⊆ Z → Φ W ⊆ Φ Z := fun h p hp => (mem _ _).2 ⟨((mem _ _).1 hp).1, h ((mem _ _).1 hp).2⟩
  have sub : ∀ {W Z}, aux_sym_223 Y 𝓖 W → (Φ W ⊆ Φ Z ↔ W ⊆ Z) := fun {W Z} hW => ⟨fun h q hq => by
    obtain ⟨p, hp, rfl⟩ := hφ.ge (aux_sym_2906 W hW hq)
    exact ((mem _ _).1 (h ((mem _ _).2 ⟨hp, hq⟩))).2, mono⟩
  have aux_sym_10564 : ∀ {W Z}, aux_sym_223 Y 𝓖 W → aux_sym_223 Y 𝓖 Z → (Φ W ⊂ Φ Z ↔ W ⊂ Z) := fun hW aux_sym_5944 => by
    rw [Set.ssubset_def, Set.ssubset_def, sub hW, sub aux_sym_5944]
  have un : ∀ W Z, Φ W ∪ Φ Z = Φ (W ∪ Z) := fun W Z => Set.ext fun p => by
    simp only [Set.mem_union, mem, and_or_left]
  have it : ∀ W Z, Φ W ∩ Φ Z = Φ (W ∩ Z) := fun W Z => Set.ext fun p => by
    simp only [Set.mem_inter_iff, mem]; tauto
  have v1 : ∀ W, auxDef_14139 Y 𝓖 W → auxDef_14139 X 𝓕 (Φ W) := by
    rintro W ⟨a, ⟨q, hq⟩, b⟩
    obtain ⟨p, hp, rfl⟩ := hφ.ge (aux_sym_2906 W a hq)
    refine ⟨c1 W a, ⟨p, (mem _ _).2 ⟨hp, hq⟩⟩, fun U V hU hV h => ?_⟩
    obtain ⟨U, u, rfl⟩ := c2 U hU
    obtain ⟨V, v, rfl⟩ := c2 V hV
    rw [un, sub a] at h
    exact (b U V u v h).imp mono mono
  have v2 : ∀ W, auxDef_14139 X 𝓕 W → ∃ W', auxDef_14139 Y 𝓖 W' ∧ W = Φ W' := by
    rintro W ⟨a, ⟨p, hp⟩, b⟩
    obtain ⟨W, w, rfl⟩ := c2 W a
    exact ⟨W, ⟨w, ⟨_, ((mem _ _).1 hp).2⟩, fun U V u v h =>
      (b _ _ (c1 U u) (c1 V v) (un U V ▸ mono h)).imp (sub w).1 (sub w).1⟩, rfl⟩
  have ch : ∀ W, aux_decl_20 X 𝓕 (Φ W) = aux_decl_20 Y 𝓖 W := fun W => Set.ext fun k => by
    constructor
    · rintro ⟨c, a, b⟩
      choose c' d e using fun i => v2 _ (b i).1
      exact ⟨c', fun i j hij => (aux_sym_10564 (d i).1 (d j).1).1 (e i ▸ e j ▸ a hij),
        fun i => ⟨d i, (sub (d i).1).1 (e i ▸ (b i).2)⟩⟩
    · rintro ⟨c, a, b⟩
      exact ⟨fun i => Φ (c i), fun i j hij => (aux_sym_10564 (b i).1.1 (b j).1.1).2 (a hij), fun i => ⟨v1 _ (b i).1, mono (b i).2⟩⟩
  have aux_sym_3558 : ∀ W, dim X 𝓕 (Φ W) = dim Y 𝓖 W := fun W => congrArg sSup (ch W)
  have aux_sym_3724 : ∀ W, aux_sym_223 Y 𝓖 W → aux_sym_3781 X 𝓕 S (Φ W) = aux_sym_3781 Y 𝓖 T W := fun W w => by
    have : {k | ∃ U, S U ∧ Φ W ⊆ U ∧ dim X 𝓕 U = k} = {k | ∃ U, T U ∧ W ⊆ U ∧ dim Y 𝓖 U = k} := Set.ext fun k => by
      constructor
      · rintro ⟨U, a, b, c⟩
        obtain ⟨U, u, rfl⟩ := (hS U).1 a
        exact ⟨U, u, (sub w).1 b, (aux_sym_3558 U).symm.trans c⟩
      · rintro ⟨U, a, b, c⟩
        exact ⟨Φ U, (hS _).2 ⟨U, a, rfl⟩, mono b, (aux_sym_3558 U).trans c⟩
    rw [aux_sym_3781, aux_sym_3781, this, aux_sym_3558]
  have a1 : ∀ U V W, auxDef_552 Y 𝓖 T U V W → auxDef_552 X 𝓕 S (Φ U) (Φ V) (Φ W) := by
    rintro U V W ⟨Z, a, b, ⟨⟨c, d⟩, e⟩, f⟩
    refine ⟨Φ Z, (hS _).2 ⟨Z, a, rfl⟩, mono b, ⟨⟨v1 W c, (it V Z).symm ▸ mono d⟩, fun W' h h' => ?_⟩, by
      simpa only [aux_sym_3558] using f⟩
    obtain ⟨W', w, rfl⟩ := v2 W' h.1
    exact mono (e ⟨w, (sub w.1).1 (it V Z ▸ h.2)⟩ ((sub c.1).1 h'))
  have a2 : ∀ U V W, auxDef_552 X 𝓕 S (Φ U) (Φ V) W → ∃ W', auxDef_552 Y 𝓖 T U V W' ∧ W = Φ W' := by
    rintro U V W ⟨Z, a, b, ⟨⟨c, d⟩, e⟩, f⟩
    obtain ⟨Z, z, rfl⟩ := (hS Z).1 a
    obtain ⟨W, w, rfl⟩ := v2 W c
    exact ⟨W, ⟨Z, z, (sub (aux_sym_2634 Z z).1).1 b, ⟨⟨w, (sub w.1).1 (it V Z ▸ d)⟩, fun W' h h' =>
      (sub h.1.1).1 (e ⟨v1 W' h.1, (it V Z).symm ▸ mono h.2⟩ (mono h'))⟩, by simpa only [aux_sym_3558] using f⟩, rfl⟩
  refine ⟨⟨fun p hp => ?_, fun W hW => ?_, fun U hU => ?_, ?_, fun W hW => ?_⟩, fun V hV => ?_, fun U V hU hV h => ?_⟩
  · have : aux_decl_443 R {p} = Φ (aux_decl_443 R' {φ p}) := Set.ext fun q => by simp [aux_decl_443, mem, hR p hp]
    exact this ▸ v1 _ (aux_sym_7014 _ (h_step_14308 p hp))
  · obtain ⟨W, w, rfl⟩ := c2 W hW
    refine Set.ext fun q => ⟨?_, fun h => ?_⟩
    · rintro ⟨p, a, b⟩
      obtain ⟨c, d⟩ := (mem _ _).1 a
      obtain ⟨e, f⟩ := (hR p c q).1 b
      exact (mem _ _).2 ⟨e, (aux_sym_619 W w).le ⟨_, d, f⟩⟩
    · obtain ⟨c, d⟩ := (mem _ _).1 h
      obtain ⟨p', e, f⟩ := (aux_sym_619 W w).ge d
      obtain ⟨p, hp, rfl⟩ := hφ.ge (aux_sym_2906 W w e)
      exact ⟨p, (mem _ _).2 ⟨hp, e⟩, (hR p hp q).2 ⟨c, f⟩⟩
  · obtain ⟨U, u, rfl⟩ := (hS U).1 hU
    exact v1 U (aux_sym_2634 U u)
  · have : Φ Y = X := Set.ext fun p => (mem _ _).trans ⟨And.left, fun h => ⟨h, h_step_14308 p h⟩⟩
    have e := ch Y
    rw [this] at e
    exact e ▸ aux_sym_6603
  · obtain ⟨W, w, rfl⟩ := v2 W hW
    obtain ⟨U, ⟨a, b⟩, c⟩ := h_step_14060 W w
    refine ⟨Φ U, ⟨(hS _).2 ⟨U, a, rfl⟩, mono b⟩, fun U' h => ?_⟩
    obtain ⟨U', u, rfl⟩ := (hS U').1 h.1
    exact mono (c ⟨u, (sub w.1).1 h.2⟩)
  · obtain ⟨V, v, rfl⟩ := v2 V hV
    refine ((h_step_36088 V v).image Φ).subset ?_
    rintro W ⟨a, b, c⟩
    obtain ⟨W, w, rfl⟩ := v2 W a
    refine ⟨W, ⟨w, (sub w.1).1 b, fun W' w' d e => ?_⟩, rfl⟩
    rw [← aux_sym_3724 W w.1, ← aux_sym_3724 W' w'.1]
    exact c _ (v1 W' w') ((aux_sym_10564 w.1 w'.1).2 d) (mono e)
  · obtain ⟨U, u, rfl⟩ := (hS U).1 hU
    obtain ⟨V, v, rfl⟩ := v2 V hV
    obtain ⟨𝒬, a, b, c⟩ := h_step_43116 U V u v ((sub v.1).1 h)
    refine ⟨Φ '' 𝒬, a.image Φ, ?_, fun W hW => ?_⟩
    · rintro _ ⟨W, w, rfl⟩
      exact a1 U V W (b W w)
    · obtain ⟨W, w, rfl⟩ := a2 U V W hW
      obtain ⟨Z, z, e⟩ := c W w
      exact ⟨Φ Z, ⟨Z, z, rfl⟩, mono e⟩

end AuxNs1671.C

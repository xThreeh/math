# Blueprint of `LensShearTen`

This page connects the paper [An isothermal elliptical galaxy with shear can have ten bright images](../../preprints/isothermal-elliptical-galaxy-with-shear-can-have-ten-bright-images/README.md) with its [proof in Lean](Main.lean). Each name links to its line in the file.

The Lean proof does not follow the proof of the paper. The paper finds the images through the sign changes of a function of one variable. Lean starts from ten approximate points and proves that there is a solution next to each one. Both prove the same theorem.

## What to read first

A reader has to compare two definitions and two theorems with the paper. They are repeated without proofs in [`Challenge/LensShearTen.lean`](../Challenge/LensShearTen.lean).

| Lean | Meaning | In the paper |
|---|---|---|
| [`Bright`](https://github.com/xThreeh/math/blob/1f67117b1528a2e6339bdcf970e0d1a3765bcc07/lean/LensShearTen/Main.lean#L18) | $\zeta$ solves $\zeta=\arcsin(k/\overline{\zeta})+\omega+\alpha\overline{\zeta}$. The arcsine is a number $s$ with $\sin s=k/\overline{\zeta}$ and real part strictly between $-\pi/2$ and $\pi/2$. | Equation (1), where $k$ is called $c$ |
| [`Outside`](https://github.com/xThreeh/math/blob/1f67117b1528a2e6339bdcf970e0d1a3765bcc07/lean/LensShearTen/Main.lean#L293) | $\zeta$ is outside the ellipse with foci $\pm k$ and axes in ratio $40:1$. | The galaxy with $b/a=1/40$ |
| [`ten_bright_images`](https://github.com/xThreeh/math/blob/1f67117b1528a2e6339bdcf970e0d1a3765bcc07/lean/LensShearTen/Main.lean#L419) | For $k=2.028$, $\alpha=-0.132$ and $\omega=0.927i$ there are ten different solutions, all of them outside the ellipse. | Theorem 1 |
| [`not_at_most_eight`](https://github.com/xThreeh/math/blob/1f67117b1528a2e6339bdcf970e0d1a3765bcc07/lean/LensShearTen/Main.lean#L455) | It is false that there are at most eight solutions for every $k>0$, every $\omega$ and every shear with $\lvert\alpha\rvert<1$. | Conjecture 4.1 (ii) of Khavinson and Lundberg |

## Dependencies

An arrow goes from a result to one that uses it. Rectangles are theorems and rounded boxes are definitions or computations. Every theorem is proved in Lean.

```mermaid
flowchart TD
  exp_norm_le["exp_norm_le"] --> bounds["sin_norm_le, cos_norm_le"]
  bounds --> lip["sin_lip, cos_lip"]
  lip --> newton["newton"]
  arg["norm_arg'_sub_le"] --> newton
  arg --> image
  series_spec["series_spec"] --> exp_series["exp_series"]
  exp_series --> image["image_of_check"]
  newton --> image
  exact["toC_argG and the other rules of exact arithmetic"] --> image
  sq_ge["sq_ge"] --> image
  check(["check"]) --> image
  Bright(["Bright"]) --> image
  Outside(["Outside"]) --> image
  check --> centers_check["centers_check"]
  centers(["centers"]) --> centers_check
  centers --> centers_apart["centers_apart"]
  image --> ten["ten_bright_images"]
  centers_check --> ten
  centers_apart --> ten
  ten --> eight["not_at_most_eight"]
```

## The steps

Write $A(z)=z-\omega-\alpha\overline{z}$ for the numbers of the theorem. A solution is a zero of $H(z)=\overline{z}\sin A(z)-k$ for which the real part of $A(z)$ is strictly between $-\pi/2$ and $\pi/2$.

1. **Bounds for the sine and the cosine.** If $\lvert w\rvert\le2$, then $\lvert\sin w\rvert\le8$ and $\lvert\cos w\rvert\le8$, and both functions change by at most $8\lvert v-w\rvert$ between $v$ and $w$. Lean: [`exp_norm_le`](https://github.com/xThreeh/math/blob/1f67117b1528a2e6339bdcf970e0d1a3765bcc07/lean/LensShearTen/Main.lean#L37), [`sin_norm_le`](https://github.com/xThreeh/math/blob/1f67117b1528a2e6339bdcf970e0d1a3765bcc07/lean/LensShearTen/Main.lean#L44), [`cos_norm_le`](https://github.com/xThreeh/math/blob/1f67117b1528a2e6339bdcf970e0d1a3765bcc07/lean/LensShearTen/Main.lean#L51), [`sin_lip`](https://github.com/xThreeh/math/blob/1f67117b1528a2e6339bdcf970e0d1a3765bcc07/lean/LensShearTen/Main.lean#L58), [`cos_lip`](https://github.com/xThreeh/math/blob/1f67117b1528a2e6339bdcf970e0d1a3765bcc07/lean/LensShearTen/Main.lean#L63).
2. **A Newton step.** Suppose that $H$ is small at $z_0$, that approximations of $\sin A(z_0)$ and $\cos A(z_0)$ are known with a small error, and that the linear part of $H$ at $z_0$ can be inverted with a bound. Then a Newton map takes the disc of radius $r$ around $z_0$ to itself and halves the distances, so it has a fixed point, which is a zero of $H$. Lean: [`norm_arg'_sub_le`](https://github.com/xThreeh/math/blob/1f67117b1528a2e6339bdcf970e0d1a3765bcc07/lean/LensShearTen/Main.lean#L29), [`newton`](https://github.com/xThreeh/math/blob/1f67117b1528a2e6339bdcf970e0d1a3765bcc07/lean/LensShearTen/Main.lean#L69).
3. **The exponential with rational numbers.** The first 24 terms of the series give $e^z$ with an error of at most $10^{-15}$ when $\lvert z\rvert\le2$. The sine and the cosine come from it. Lean: [`series_spec`](https://github.com/xThreeh/math/blob/1f67117b1528a2e6339bdcf970e0d1a3765bcc07/lean/LensShearTen/Main.lean#L239), [`exp_series`](https://github.com/xThreeh/math/blob/1f67117b1528a2e6339bdcf970e0d1a3765bcc07/lean/LensShearTen/Main.lean#L253).
4. **A finite check.** [`check`](https://github.com/xThreeh/math/blob/1f67117b1528a2e6339bdcf970e0d1a3765bcc07/lean/LensShearTen/Main.lean#L286) tests, with rational numbers only, the conditions of step 2 with $r=10^{-8}$, the condition on the real part and the position outside the ellipse. If a point passes, there is a bright image at a distance of at most $10^{-8}$ from it. Lean: [`image_of_check`](https://github.com/xThreeh/math/blob/1f67117b1528a2e6339bdcf970e0d1a3765bcc07/lean/LensShearTen/Main.lean#L301).
5. **The ten points.** The points of [`centers`](https://github.com/xThreeh/math/blob/1f67117b1528a2e6339bdcf970e0d1a3765bcc07/lean/LensShearTen/Main.lean#L401) pass the check, and any two of them differ by more than $2\cdot10^{-8}$ in one coordinate, so the ten images are different. Lean: [`centers_check`](https://github.com/xThreeh/math/blob/1f67117b1528a2e6339bdcf970e0d1a3765bcc07/lean/LensShearTen/Main.lean#L413), [`centers_apart`](https://github.com/xThreeh/math/blob/1f67117b1528a2e6339bdcf970e0d1a3765bcc07/lean/LensShearTen/Main.lean#L415).
6. **The theorems.** Steps 4 and 5 give the ten images. Ten is more than eight, so the bound of the conjecture fails. Lean: [`ten_bright_images`](https://github.com/xThreeh/math/blob/1f67117b1528a2e6339bdcf970e0d1a3765bcc07/lean/LensShearTen/Main.lean#L419), [`not_at_most_eight`](https://github.com/xThreeh/math/blob/1f67117b1528a2e6339bdcf970e0d1a3765bcc07/lean/LensShearTen/Main.lean#L455).

## What is not proved in Lean

- The physical model that leads to the equation.
- That there are exactly ten images, or any upper bound for their number.
- The remarks of the paper on other values of the parameters.
- The proof by sign changes, which is a second proof of the same theorem.

Lean does not say whether the two definitions mean what the paper says. That is for a reader to decide.
